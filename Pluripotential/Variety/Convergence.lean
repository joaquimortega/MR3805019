/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Equilibrium
public import Pluripotential.LocalConvergence
public import Pluripotential.Variety.Comparison
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Convergence of the Bergman measures on a variety

The theorem of Berman, Boucksom and Witt Nyström for a measure `μ` on a compact set `K` of real
points of an affine variety `X ⊆ ℂᵐ`, which may be singular or reducible (`tendsto_bergmanOn`). See
`blueprint/M18_Varieties.md`, sections 8 and 9.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {m n : ℕ}

variable {X : Set (Cn m)} {π : Cn m →L[ℂ] Cn n} {D : MvPolynomial (Fin n) ℂ} {d : ℕ}

variable {K : Set (Cn m)} {φ : Cn m → ℝ} {μ lam ν : Measure (Cn m)}

/-! ### Tools -/

/-- A smooth cut-off between a compact set and an open set. -/
theorem exists_contDiff_cutoff {S O : Set (Cn m)} (hS : IsCompact S) (hO : IsOpen O)
    (hSO : S ⊆ O) : ∃ χ : Cn m → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
      (∀ y, χ y ∈ Icc (0 : ℝ) 1) ∧ ∀ y ∈ S, χ y = 1 := by
  obtain ⟨L, hL, hSL, hLO⟩ := exists_compact_between hS hO hSO
  obtain ⟨χ, h1, h0, h01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (modelWithCornersSelf ℝ (Cn m)) (n := ⊤) hS.isClosed hSL
  have hs : tsupport χ ⊆ L := closure_minimal (fun y hy ↦ by
    by_contra hyL
    exact hy (h0 y hyL)) hL.isClosed
  exact ⟨χ, χ.contMDiff.contDiff, hL.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hLO,
    h01, fun y hy ↦ h1.self_of_nhdsSet y hy⟩

/-- The values of a chart are in `X`. -/
theorem mem_of_chart {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n}
    (hF : IsHolChart X W F h) {w : Cn n} (hw : w ∈ W) : F w ∈ X := by
  obtain ⟨U, -, hU⟩ := hF.exists_isOpen
  exact (hU.subset (mem_image_of_mem F hw)).1

/-- The image of an open subset of a chart is open in `X`. -/
theorem exists_isOpen_image {W O : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n}
    (hF : IsHolChart X W F h) (hO : IsOpen O) (hOW : O ⊆ W) :
    ∃ U : Set (Cn m), IsOpen U ∧ F '' O = X ∩ U := by
  obtain ⟨U, hU, he⟩ := hF.exists_isOpen
  obtain ⟨V, hV, hVe⟩ := _root_.continuousOn_iff'.1 hF.continuousOn O hO
  refine ⟨U ∩ V, hU.inter hV, ?_⟩
  rw [← inter_assoc, ← he, inter_comm, ← hVe]
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨by rwa [mem_preimage, hF.leftInvOn w (hOW hw)], w, hOW hw, rfl⟩
  · rintro ⟨hy, w, hw, rfl⟩
    rw [mem_preimage, hF.leftInvOn w hw] at hy
    exact ⟨w, hy, rfl⟩

/-- A chart is smooth in the real sense. -/
private theorem contDiffOn_chart {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n}
    (hF : IsHolChart X W F h) : ContDiffOn ℝ ∞ F W :=
  (hF.differentiableOn.contDiffOn_of_finiteDimensional hF.isOpen).restrict_scalars ℝ

/-- A test function on `ℂᵐ` whose support meets `X` only in a part of a chart gives a test function
in the chart. -/
private theorem exists_contDiff_comp_chart {W O : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n}
    (hF : IsHolChart X W F h) (hXc : IsClosed X) (hOW : O ⊆ W) {f : Cn m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hfs : X ∩ tsupport f ⊆ F '' O) :
    ∃ g : Cn n → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ O ∧
      ∀ w ∈ W, g w = f (F w) := by
  classical
  set T : Set (Cn n) := h '' (X ∩ tsupport f)
  have hT : IsCompact T := (hfc.isCompact.inter_left hXc).image_of_continuousOn
    (hF.continuousOn.mono (hfs.trans (image_mono hOW)))
  have hTO : T ⊆ O := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hfs hy
    rwa [hF.leftInvOn w (hOW hw)]
  have h0 : ∀ w ∉ T, W.indicator (fun w ↦ f (F w)) w = 0 := fun w hw ↦ by
    by_cases hwW : w ∈ W
    · rw [indicator_of_mem hwW]
      refine image_eq_zero_of_notMem_tsupport fun hs ↦ hw ?_
      exact ⟨F w, ⟨mem_of_chart hF hwW, hs⟩, hF.leftInvOn w hwW⟩
    · exact indicator_of_notMem hwW _
  have hs : tsupport (W.indicator fun w ↦ f (F w)) ⊆ T :=
    closure_minimal (fun w hw ↦ by by_contra hwT; exact hw (h0 w hwT)) hT.isClosed
  refine ⟨W.indicator fun w ↦ f (F w), ?_, hT.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans hTO, fun w hw ↦ indicator_of_mem hw _⟩
  refine contDiff_iff_contDiffAt.2 fun w ↦ ?_
  by_cases hw : w ∈ W
  · refine ((hf.comp_contDiffOn (contDiffOn_chart hF)).contDiffAt
      (hF.isOpen.mem_nhds hw)).congr_of_eventuallyEq ?_
    filter_upwards [hF.isOpen.mem_nhds hw] with x hx using indicator_of_mem hx _
  · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [hT.isClosed.isOpen_compl.mem_nhds fun h ↦ hw (hOW (hTO h))] with x hx
    exact h0 x hx

/-- The lift is carried by `X`. -/
theorem lam_compl_eq_zero (hl : IsLift X π D d lam) : lam Xᶜ = 0 :=
  measure_mono_null (compl_subset_compl.2 (show goodPart X π D ⊆ X from fun _ hy ↦ hy.1))
    hl.compl_eq_zero

/-! ### The limit in the charts -/

/-- In a small ball of a chart, the Monge–Ampère measures of an increasing sequence in the class
with limit the envelope, and those of a decreasing sequence with limit the regularized envelope,
have the same limit. -/
theorem IsLift.exists_tendsto_chart_of_antitone (hl : IsLift X π D d lam) (hX : IsCover X π D d)
    (hK : IsCompact K) (hφ : Continuous φ) (hb : IsLocallyBoundedOn X K φ) {v : ℕ → Cn m → ℝ}
    (hv : ∀ j, v j ∈ smoothClass K φ) (hvm : ∀ y, Monotone fun j ↦ v j y)
    (hlim : ∀ᵐ y ∂lam, Tendsto (fun j ↦ v j y) atTop (𝓝 (envelope K φ y))) {W : Set (Cn n)}
    {F : Cn n → Cn m} {h : Cn m → Cn n} (hF : IsHolChart X W F h) {w₀ : Cn n} {r : ℝ}
    (hrW : ball w₀ r ⊆ W) {w : ℕ → Cn n → ℝ} (hw : ∀ j, IsSmoothPshOn (w j) (ball w₀ r))
    (hwm : ∀ z ∈ ball w₀ r, Antitone fun j ↦ w j z) {B : ℝ}
    (hwB : ∀ j, ∀ z ∈ ball w₀ r, w j z ≤ B)
    (hwl : ∀ z ∈ ball w₀ r, Tendsto (fun j ↦ w j z) atTop (𝓝 (envelopeReg X K φ (F z))))
    {f : Cn n → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ ball w₀ r) :
    ∃ I : ℝ, Tendsto (fun j ↦ ∫ z, f z * maDensity (fun x ↦ v j (F x)) z) atTop (𝓝 I) ∧
      Tendsto (fun j ↦ ∫ z, f z * maDensity (w j) z) atTop (𝓝 I) := by
  obtain ⟨C, hC⟩ := (hv 0).2.2.1
  have hvV (j : ℕ) (z : Cn n) (hz : z ∈ ball w₀ r) : v j (F z) ≤ envelopeReg X K φ (F z) :=
    (hb.le_envelope (hv j) (mem_of_chart hF (hrW hz))).trans
      (hb.envelope_le_envelopeReg hK hφ (mem_of_chart hF (hrW hz)))
  have hae : ∀ᵐ z ∂volume.restrict (ball w₀ r),
      Tendsto (fun j ↦ w j z - v j (F z)) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hrW (hl.ae_comp_chart hX hF hlim),
      ae_restrict_of_ae_restrict_of_subset hrW (hF.ae_envelopeReg_eq hK hφ hb),
      ae_restrict_mem measurableSet_ball] with z h1 h2 hz
    have h3 := hwl z hz
    rw [h2] at h3
    simpa using h3.sub h1
  exact exists_tendsto_integral_maDensity (v := fun j z ↦ v j (F z)) (w := w) (B := max B C)
    (fun j ↦ ((hv j).1.isSmoothPshOn univ).comp isOpen_univ isOpen_ball
      (hF.differentiableOn.mono hrW) (mapsTo_univ _ _)) hw (fun z _ i j hij ↦ hvm (F z) hij) hwm
    (fun i j z hz ↦ (hvV j z hz).trans ((hwm z hz).le_of_tendsto (hwl z hz) i))
    (fun j z _ ↦ by
      have h1 : v 0 (F z) ≤ v j (F z) := hvm (F z) (Nat.zero_le j)
      linarith [hC (F z), logWeight_nonneg (F z), le_max_right B C])
    (fun j z hz ↦ (hwB j z hz).trans (le_max_left _ _)) hae hf hfc hfs

/-- **Identification of the limit in the charts.** -/
theorem IsEquilibriumOn.exists_tendsto_chart (hν : IsEquilibriumOn n X K φ ν)
    (hX : IsCover X π D d) (hl : IsLift X π D d lam) (hK : IsCompact K) (hφ : Continuous φ)
    (hb : IsLocallyBoundedOn X K φ) {v : ℕ → Cn m → ℝ} (hv : ∀ j, v j ∈ smoothClass K φ)
    (hvm : ∀ y, Monotone fun j ↦ v j y)
    (hlim : ∀ᵐ y ∂lam, Tendsto (fun j ↦ v j y) atTop (𝓝 (envelope K φ y))) {W : Set (Cn n)}
    {F : Cn n → Cn m} {h : Cn m → Cn n} (hF : IsHolChart X W F h) {w₀ : Cn n} (hw₀ : w₀ ∈ W) :
    ∃ r > 0, ball w₀ r ⊆ W ∧ ∀ f : Cn n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ ball w₀ r →
        Tendsto (fun j ↦ ∫ w, f w * maDensity (fun x ↦ v j (F x)) w) atTop
          (𝓝 (∫ y in F '' W, f (h y) ∂ν)) := by
  obtain ⟨r, w, B, hr, hrW, hw, hwm, hwB, hwl⟩ := hF.exists_antitone_tendsto hK hφ hb hw₀
  refine ⟨r, hr, hrW, fun f hf hfc hfs ↦ ?_⟩
  obtain ⟨I, hI1, hI2⟩ := hl.exists_tendsto_chart_of_antitone hX hK hφ hb hv hvm hlim hF hrW hw
    hwm hwB hwl hf hfc hfs
  have h1 := hν.isMongeAmpere W F h hF (ball w₀ r) w isOpen_ball hrW hw hwm hwl f hf.continuous
    hfc hfs
  rwa [tendsto_nhds_unique hI2 h1] at hI1

/-! ### The limit on the good part -/

/-- Test functions are integrable for the Monge–Ampère measures on the good part. -/
theorem integrable_mul_liftDensity (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    {u : Cn m → ℝ} (hu : IsSmoothPsh u) {L : ℝ} (hL : 0 ≤ L) (hug : HasLogGrowth L u)
    {f : Cn m → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ y, |f y| ≤ B) :
    Integrable (fun y ↦ f y * liftDensity X π u y) lam :=
  (hX.integral_liftDensity_le hl hu hL hug).1.bdd_mul hf.aestronglyMeasurable
    (Eventually.of_forall hB)

/-- The integral of a test function that lives in one sheet. -/
private theorem integral_mul_liftDensity_sheet (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    {z : Cn n} {r : ℝ} {σ : Fin d → Cn n → Cn m} (h : IsSheets X π D z r σ) {u : Cn m → ℝ}
    (hu : IsSmoothPsh u) (hug : HasLogGrowth 1 u) {f : Cn m → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) {i : Fin d} (hfs : X ∩ tsupport f ⊆ σ i '' ball z r)
    {g : Cn n → ℝ} (hg : ∀ w ∈ ball z r, g w = f (σ i w)) (hgs : tsupport g ⊆ ball z r) :
    ∫ y, f y * liftDensity X π u y ∂lam = ∫ w, g w * maDensity (fun x ↦ u (σ i x)) w := by
  obtain ⟨B, hB⟩ := hf.bounded_above_of_compact_support hfc
  have hint := integrable_mul_liftDensity hX hl hu zero_le_one hug hf hB
  have hin : ∀ y ∈ X, f y ≠ 0 → ∃ w ∈ ball z r, σ i w = y := fun y hy h0 ↦
    hfs ⟨hy, subset_tsupport f h0⟩
  have hae : ∀ᵐ y ∂lam, y ∈ X := mem_ae_iff.2 (lam_compl_eq_zero hl)
  have h1 : ∫ y in π ⁻¹' ball z r, f y * liftDensity X π u y ∂lam =
      ∫ y, f y * liftDensity X π u y ∂lam := by
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [hae] with y hy hyb
    by_contra h0
    obtain ⟨w, hw, rfl⟩ := hin y hy (left_ne_zero_of_mul h0)
    exact hyb (by rwa [mem_preimage, h.proj i w hw])
  have hint' := hint.restrict (s := π ⁻¹' ball z r)
  rw [hl.restrict_preimage_ball h, integrable_finsetSum_measure] at hint'
  have hm (k : Fin d) : AEMeasurable (σ k) (volume.restrict (ball z r)) :=
    h.aemeasurable k Subset.rfl
  rw [← h1, hl.restrict_preimage_ball h, integral_finsetSum_measure hint',
    Finset.sum_eq_single i, integral_map (hm i) (hint' i (Finset.mem_univ i)).1]
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball z r)
      (f := fun w ↦ g w * maDensity (fun x ↦ u (σ i x)) w) fun w hw ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hs ↦ hw (hgs hs), zero_mul]]
    refine setIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
    simp only [hg w hw, h.liftDensity_eq u i hw]
  · intro k _ hki
    rw [integral_map (hm k) (hint' k (Finset.mem_univ k)).1]
    refine (setIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_).trans (integral_zero _ _)
    by_contra h0
    obtain ⟨w', hw', he⟩ := hin _ (h.mem k w hw) (left_ne_zero_of_mul h0)
    have h2 := congrArg π he
    rw [h.proj i w' hw', h.proj k w hw] at h2
    subst h2
    exact hki (h.injective _ hw he).symm
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

/-- The images of the charts are Borel sets. -/
theorem measurableSet_image_chart {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n}
    (hF : IsHolChart X W F h) (hXc : IsClosed X) : MeasurableSet (F '' W) := by
  obtain ⟨V, hV, hVe⟩ := hF.exists_isOpen
  rw [hVe]
  exact hXc.measurableSet.inter hV.measurableSet

/-- The limit on the good part for the test functions that live near a given point. -/
private theorem exists_tendsto_sheet (hν : IsEquilibriumOn n X K φ ν)
    (hX : IsCover X π D d) (hl : IsLift X π D d lam) (hK : IsCompact K) (hφ : Continuous φ)
    (hb : IsLocallyBoundedOn X K φ) {v : ℕ → Cn m → ℝ} (hv : ∀ j, v j ∈ smoothClass K φ)
    (hvm : ∀ y, Monotone fun j ↦ v j y)
    (hlim : ∀ᵐ y ∂lam, Tendsto (fun j ↦ v j y) atTop (𝓝 (envelope K φ y))) {y₀ : Cn m}
    (hy₀ : y₀ ∈ goodPart X π D) :
    ∃ U : Set (Cn m), IsOpen U ∧ y₀ ∈ U ∧ ∀ f : Cn m → ℝ, ContDiff ℝ ∞ f →
      HasCompactSupport f → tsupport f ⊆ U →
        Tendsto (fun j ↦ ∫ y, f y * liftDensity X π (v j) y ∂lam) atTop
          (𝓝 (∫ y in goodPart X π D, f y ∂ν)) := by
  obtain ⟨r, σ, i, h, hy, hi⟩ := hX.exists_sheet hy₀
  have hF := h.isHolChart i
  obtain ⟨r', hr', hrr, ht⟩ := hν.exists_tendsto_chart hX hl hK hφ hb hv hvm hlim hF hy
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_image hF isOpen_ball hrr
  refine ⟨U, hU, (hUe.subset ⟨π y₀, mem_ball_self hr', hi⟩).2, fun f hf hfc hfs ↦ ?_⟩
  have hfs' : X ∩ tsupport f ⊆ σ i '' ball (π y₀) r' := fun y hy ↦
    hUe.symm.subset ⟨hy.1, hfs hy.2⟩
  obtain ⟨g, hg, hgc, hgs, hge⟩ := exists_contDiff_comp_chart hF hX.isClosed hrr hf hfc hfs'
  have h2 : ∫ y in σ i '' ball (π y₀) r, g (π y) ∂ν = ∫ y in goodPart X π D, f y ∂ν := by
    rw [setIntegral_congr_fun (g := f) (measurableSet_image_chart hF hX.isClosed)]
    · refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hX.measurableSet_goodPart
        ?_ ?_).symm
      · rintro _ ⟨w, hw, rfl⟩
        exact h.mem_goodPart i hw
      · intro y hy
        by_contra h0
        exact hy.2 (image_mono hrr (hfs' ⟨hy.1.1, subset_tsupport f h0⟩))
    · rintro _ ⟨w, hw, rfl⟩
      simp only [h.proj i w hw, hge w hw]
  rw [← h2]
  refine (ht g hg hgc hgs).congr fun j ↦ ?_
  exact (integral_mul_liftDensity_sheet hX hl h (hv j).1 (hv j).2.1 hf.continuous hfc
    (hfs'.trans (image_mono hrr)) hge (hgs.trans hrr)).symm

/-- The limit on the good part, for test functions that are smooth on `ℂᵐ` near it. -/
theorem IsEquilibriumOn.tendsto_integral_liftDensity (hν : IsEquilibriumOn n X K φ ν)
    (hX : IsCover X π D d) (hl : IsLift X π D d lam) (hK : IsCompact K) (hφ : Continuous φ)
    (hb : IsLocallyBoundedOn X K φ) {v : ℕ → Cn m → ℝ} (hv : ∀ j, v j ∈ smoothClass K φ)
    (hvm : ∀ y, Monotone fun j ↦ v j y)
    (hlim : ∀ᵐ y ∂lam, Tendsto (fun j ↦ v j y) atTop (𝓝 (envelope K φ y))) {f : Cn m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfs : ∀ y ∈ tsupport f, polyEval D (π y) ≠ 0) :
    Tendsto (fun j ↦ ∫ y, f y * liftDensity X π (v j) y ∂lam) atTop
      (𝓝 (∫ y in goodPart X π D, f y ∂ν)) := by
  have := hν.isFiniteMeasure
  have hS : IsCompact (X ∩ tsupport f) := hfc.isCompact.inter_left hX.isClosed
  choose! U hU hyU hUt using fun y (hy : y ∈ X ∩ tsupport f) ↦
    exists_tendsto_sheet hν hX hl hK hφ hb hv hvm hlim (y₀ := y) ⟨hy.1, hfs y hy.2⟩
  obtain ⟨t, htS, htc⟩ := hS.elim_nhds_subcover U fun y hy ↦ (hU y hy).mem_nhds (hyU y hy)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (modelWithCornersSelf ℝ (Cn m)) hS.isClosed (fun i : t ↦ U i) (fun i ↦ hU i (htS i i.property))
    fun y hy ↦ by
      obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 (htc hy)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, h⟩
  have hρs (i : t) : ContDiff ℝ ∞ (ρ i) := (ρ i).contMDiff.contDiff
  have hc (i : t) : HasCompactSupport fun y ↦ ρ i y * f y := hfc.mul_left
  have hs (i : t) : ContDiff ℝ ∞ fun y ↦ ρ i y * f y := (hρs i).mul hf
  have hsum : ∀ y ∈ X, f y = ∑ i, ρ i y * f y := fun y hy ↦ by
    by_cases hyf : y ∈ tsupport f
    · have h1 := ρ.sum_eq_one ⟨hy, hyf⟩
      rw [finsum_eq_sum_of_fintype] at h1
      rw [← Finset.sum_mul, h1, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hyf]
  have h1 : ∫ y in goodPart X π D, f y ∂ν = ∑ i, ∫ y in goodPart X π D, ρ i y * f y ∂ν := by
    rw [← integral_finsetSum _ fun i _ ↦
      ((hs i).continuous.integrable_of_hasCompactSupport (hc i)).integrableOn]
    exact setIntegral_congr_fun hX.measurableSet_goodPart fun y hy ↦ hsum y hy.1
  have h2 (j : ℕ) : ∫ y, f y * liftDensity X π (v j) y ∂lam =
      ∑ i, ∫ y, ρ i y * f y * liftDensity X π (v j) y ∂lam := by
    rw [← integral_finsetSum _ fun i _ ↦ by
      obtain ⟨B, hB⟩ := (hs i).continuous.bounded_above_of_compact_support (hc i)
      exact integrable_mul_liftDensity hX hl (hv j).1 zero_le_one (hv j).2.1 (hs i).continuous hB]
    refine integral_congr_ae ?_
    filter_upwards [(mem_ae_iff.2 (lam_compl_eq_zero hl) : ∀ᵐ y ∂lam, y ∈ X)] with y hy
    rw [← Finset.sum_mul, ← hsum y hy]
  simp only [h1, h2]
  refine tendsto_finsetSum _ fun i _ ↦ hUt i (htS i i.property) _ (hs i) (hc i) ?_
  exact (tsupport_mul_subset_left (f := ρ i) (g := f)).trans (hρ i)

/-! ### The mass of the equilibrium measure -/

/-- Cut-offs of the good part that carry almost all the mass of the Monge–Ampère measures of an
increasing sequence, uniformly. -/
theorem exists_cutoff_tail (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    (hμ : IsNondegenerateOn X K μ) (hφ : Continuous φ) (hb : IsLocallyBoundedOn X K φ)
    {v : ℕ → Cn m → ℝ} (hv : ∀ j, v j ∈ smoothClass K φ) (hvm : ∀ y, Monotone fun j ↦ v j y) :
    ∃ C' : ℝ, ∀ A : ℝ, 1 ≤ A → ∃ χ : Cn m → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ y ∈ tsupport χ, polyEval D (π y) ≠ 0) ∧ (∀ y, χ y ∈ Icc (0 : ℝ) 1) ∧
        ∀ j, d * (1 - C' / √A) ≤ ∫ y, χ y * liftDensity X π (v j) y ∂lam := by
  obtain ⟨C₁, hC₁⟩ := (hv 0).2.2.1
  obtain ⟨C₂, hC₂⟩ := hX.exists_envelope_le hμ.isCompact hφ hb
  obtain ⟨C', -, hC'⟩ := hX.exists_le_setIntegral_liftDensity hl hμ (max C₁ C₂)
  refine ⟨C', fun A hA ↦ ?_⟩
  have hSc := hX.isCompact_exhaustion_le A
  obtain ⟨χ, hχ, hχc, hχs, hχ01, hχ1⟩ := exists_contDiff_cutoff hSc
    ((isOpen_ne.preimage (continuous_polyEval D)).preimage π.continuous) fun y hy ↦ hy.1.2
  refine ⟨χ, hχ, hχc, hχs, hχ01, fun j ↦ ?_⟩
  have hint : Integrable (fun y ↦ χ y * liftDensity X π (v j) y) lam :=
    integrable_mul_liftDensity hX hl (hv j).1 zero_le_one (hv j).2.1 hχ.continuous (B := 1)
      fun y ↦ by rw [abs_of_nonneg (hχ01 y).1]; exact (hχ01 y).2
  refine (hC' A hA (v j) (hv j).1 (fun y ↦ ?_) (hv j).2.1 fun y hy ↦ ?_).trans ?_
  · have h1 : v 0 y ≤ v j y := hvm y (Nat.zero_le j)
    linarith [hC₁ y, le_max_left C₁ C₂]
  · linarith [hC₂ y hy, hb.le_envelope (hv j) hy.1, le_max_right C₁ C₂]
  · rw [setIntegral_congr_fun (g := fun y ↦ χ y * liftDensity X π (v j) y)
      hSc.isClosed.measurableSet fun y hy ↦ by simp only [hχ1 y hy, one_mul]]
    refine setIntegral_le_integral hint ?_
    filter_upwards [hl.ae_mem_goodPart] with y hy
    exact mul_nonneg (hχ01 y).1 (hX.liftDensity_nonneg (hv j).1 hy)

/-- The equilibrium measure has at least the mass `d` on the good part. -/
theorem IsEquilibriumOn.le_measureReal_goodPart (hν : IsEquilibriumOn n X K φ ν)
    (hX : IsCover X π D d) (hμ : IsNondegenerateOn X K μ) (hφ : Continuous φ)
    (hb : IsLocallyBoundedOn X K φ) : (d : ℝ) ≤ ν.real (goodPart X π D) := by
  have := hν.isFiniteMeasure
  obtain ⟨lam, hl⟩ := hX.exists_isLift
  obtain ⟨v, hv, hvm, hlim'⟩ := hb.exists_monotone_tendsto hμ.isCompact hφ
  have hlim : ∀ᵐ y ∂lam, Tendsto (fun j ↦ v j y) atTop (𝓝 (envelope K φ y)) :=
    hl.ae_mem_goodPart.mono fun y hy ↦ hlim' y hy.1
  obtain ⟨C', hC'⟩ := exists_cutoff_tail hX hl hμ hφ hb hv hvm
  have ht : Tendsto (fun A : ℝ ↦ d * (1 - C' / √A)) atTop (𝓝 (d * (1 - 0))) :=
    ((tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop).const_sub 1).const_mul _
  rw [sub_zero, mul_one] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop 1] with A hA
  obtain ⟨χ, hχ, hχc, hχs, hχ01, hχA⟩ := hC' A hA
  refine (ge_of_tendsto' (hν.tendsto_integral_liftDensity hX hl hμ.isCompact hφ hb hv hvm hlim
    hχ hχc hχs) hχA).trans ?_
  have h1 := setIntegral_mono (μ := ν) (s := goodPart X π D) (g := fun _ ↦ (1 : ℝ))
    (hχ.continuous.integrable_of_hasCompactSupport hχc).integrableOn
    (integrable_const _).integrableOn fun y ↦ (hχ01 y).2
  simpa using h1

/-- The mass in a chart, for a test function, outside a cut-off of the good part. -/
private theorem integral_mul_maDensity_chart_le (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n} (hF : IsHolChart X W F h)
    {u : Cn m → ℝ} (hu : IsSmoothPsh u) (hug : HasLogGrowth 1 u) {χ : Cn m → ℝ}
    (hχ : Continuous χ) (hχ01 : ∀ y, χ y ∈ Icc (0 : ℝ) 1) {G : Cn n → ℝ} (hG : Continuous G)
    (hG0 : ∀ w, 0 ≤ G w) (hGW : ∀ w ∉ W, G w = 0) (hGχ : ∀ w ∈ W, G w ≤ 1 - χ (F w)) {M : ℝ}
    (hM : M ≤ ∫ y, χ y * liftDensity X π u y ∂lam) :
    ∫ w, G w * maDensity (fun x ↦ u (F x)) w ≤ d - M := by
  have hus : IsSmoothPshOn (fun x ↦ u (F x)) W := (hu.isSmoothPshOn univ).comp isOpen_univ
    hF.isOpen hF.differentiableOn (mapsTo_univ _ _)
  have hW := hF.isOpen.measurableSet
  have hma : ∀ w ∈ W, 0 ≤ maDensity (fun x ↦ u (F x)) w := fun w hw ↦ by
    have := (Complex.le_def.1 (hus.posSemidef w hw).det_nonneg).1
    exact mul_nonneg (by positivity) (by simpa using this)
  obtain ⟨hi, hle⟩ := hX.integral_liftDensity_le hl hu zero_le_one hug
  have hiχ : Integrable (fun y ↦ χ y * liftDensity X π u y) lam :=
    integrable_mul_liftDensity hX hl hu zero_le_one hug hχ (B := 1)
      fun y ↦ by rw [abs_of_nonneg (hχ01 y).1]; exact (hχ01 y).2
  have h1 : ∫ y, (1 - χ y) * liftDensity X π u y ∂lam ≤ d - M := by
    simp only [sub_mul, one_mul]
    rw [integral_sub hi hiχ]
    rw [one_pow, mul_one] at hle
    linarith
  have hi1 : Integrable (fun y ↦ (1 - χ y) * liftDensity X π u y) lam := by
    refine (hi.sub hiχ).congr (Eventually.of_forall fun y ↦ ?_)
    simp only [Pi.sub_apply, sub_mul, one_mul]
  have h0 : 0 ≤ᵐ[lam] fun y ↦ (1 - χ y) * liftDensity X π u y := by
    filter_upwards [hl.ae_mem_goodPart] with y hy
    exact mul_nonneg (sub_nonneg.2 (hχ01 y).2) (hX.liftDensity_nonneg hu hy)
  refine le_trans ?_ h1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := W) fun w hw ↦ by
      rw [hGW w hw, zero_mul],
    integral_eq_lintegral_of_nonneg_ae ((ae_restrict_mem hW).mono fun w hw ↦
      mul_nonneg (hG0 w) (hma w hw)) ((hG.continuousOn.mul
        (continuousOn_maDensity hF.isOpen hus.contDiffOn)).aestronglyMeasurable hW)]
  refine ENNReal.toReal_le_of_le_ofReal (integral_nonneg_of_ae h0) ?_
  rw [ofReal_integral_eq_lintegral_ofReal hi1 h0]
  have h2 := hl.setLIntegral_maDensity_comp_le hX hF hu (g := fun y ↦ ENNReal.ofReal (1 - χ y))
    (by fun_prop)
  refine (setLIntegral_mono' hW fun w hw ↦ ?_).trans (h2.trans (le_of_eq ?_))
  · rw [ENNReal.ofReal_mul (hG0 w)]
    gcongr
    exact hGχ w hw
  · exact lintegral_congr fun y ↦ (ENNReal.ofReal_mul (sub_nonneg.2 (hχ01 y).2)).symm

/-- The product of a test function in a chart and a smooth function on `ℂᵐ`. -/
private theorem contDiff_mul_comp_chart {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n}
    (hF : IsHolChart X W F h) {f : Cn n → ℝ} (hf : ContDiff ℝ ∞ f) (hfs : tsupport f ⊆ W)
    {g : Cn m → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun w ↦ f w * g (F w) := by
  refine contDiff_iff_contDiffAt.2 fun w ↦ ?_
  by_cases hw : w ∈ W
  · exact hf.contDiffAt.mul ((hg.comp_contDiffOn (contDiffOn_chart hF)).contDiffAt
      (hF.isOpen.mem_nhds hw))
  · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds fun hs ↦ hw (hfs hs)] with x hx
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]

/-- Each point of a chart has a neighbourhood where the equilibrium measure has no mass outside the
good part. -/
private theorem exists_measure_diff_eq_zero (hν : IsEquilibriumOn n X K φ ν)
    (hX : IsCover X π D d) (hμ : IsNondegenerateOn X K μ) (hφ : Continuous φ)
    (hb : IsLocallyBoundedOn X K φ) {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n}
    (hF : IsHolChart X W F h) {w₀ : Cn n} (hw₀ : w₀ ∈ W) :
    ∃ U : Set (Cn m), IsOpen U ∧ F w₀ ∈ U ∧ ν ((X ∩ U) \ goodPart X π D) = 0 := by
  have := hν.isFiniteMeasure
  obtain ⟨lam, hl⟩ := hX.exists_isLift
  obtain ⟨v, hv, hvm, hlim'⟩ := hb.exists_monotone_tendsto hμ.isCompact hφ
  have hlim : ∀ᵐ y ∂lam, Tendsto (fun j ↦ v j y) atTop (𝓝 (envelope K φ y)) :=
    hl.ae_mem_goodPart.mono fun y hy ↦ hlim' y hy.1
  obtain ⟨C', hC'⟩ := exists_cutoff_tail hX hl hμ hφ hb hv hvm
  obtain ⟨r, hr, hrW, ht⟩ := hν.exists_tendsto_chart hX hl hμ.isCompact hφ hb hv hvm hlim hF hw₀
  let f : ContDiffBump w₀ := ⟨r / 3, r / 2, by positivity, by linarith⟩
  have hfs : tsupport f ⊆ ball w₀ r := by
    rw [f.tsupport_eq]
    exact closedBall_subset_ball (half_lt_self hr)
  have hW3 : ball w₀ (r / 3) ⊆ W := (ball_subset_ball (by linarith)).trans hrW
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_image hF isOpen_ball hW3
  refine ⟨U, hU, (hUe.subset ⟨w₀, mem_ball_self (by positivity), rfl⟩).2, ?_⟩
  rw [← measureReal_eq_zero_iff]
  refine le_antisymm ?_ measureReal_nonneg
  have hlt : Tendsto (fun A : ℝ ↦ d - d * (1 - C' / √A)) atTop (𝓝 (d - d * (1 - 0))) :=
    (((tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop).const_sub 1).const_mul _).const_sub _
  rw [sub_zero, mul_one, sub_self] at hlt
  refine ge_of_tendsto hlt ?_
  filter_upwards [eventually_ge_atTop 1] with A hA
  obtain ⟨χ, hχ, -, hχs, hχ01, hχA⟩ := hC' A hA
  set G : Cn n → ℝ := fun w ↦ f w * (1 - χ (F w)) with hG
  have hfW : ∀ w ∉ W, f w = 0 := fun w hw ↦
    image_eq_zero_of_notMem_tsupport fun hs ↦ hw (hrW (hfs hs))
  have hG0 : ∀ w, 0 ≤ G w := fun w ↦ mul_nonneg f.nonneg (sub_nonneg.2 (hχ01 _).2)
  have hG1 : ∀ w, G w ≤ 1 - χ (F w) := fun w ↦
    mul_le_of_le_one_left (sub_nonneg.2 (hχ01 _).2) f.le_one
  have hGs : tsupport G ⊆ tsupport f := tsupport_mul_subset_left
  have hGd : ContDiff ℝ ∞ G :=
    contDiff_mul_comp_chart hF f.contDiff (hfs.trans hrW) (contDiff_const.sub hχ)
  have h1 : ∫ y in F '' W, G (h y) ∂ν ≤ d - d * (1 - C' / √A) :=
    le_of_tendsto' (ht G hGd (f.hasCompactSupport.mul_right) (hGs.trans hfs)) fun j ↦
      integral_mul_maDensity_chart_le hX hl hF (hv j).1 (hv j).2.1 hχ.continuous hχ01
        hGd.continuous hG0 (fun w hw ↦ by simp only [hG, hfW w hw, zero_mul]) (fun w _ ↦ hG1 w)
        (hχA j)
  refine le_trans ?_ h1
  have hm := measurableSet_image_chart hF hX.isClosed
  have hi : IntegrableOn (fun y ↦ G (h y)) (F '' W) ν :=
    Integrable.of_bound ((hGd.continuous.comp_continuousOn hF.continuousOn).aestronglyMeasurable hm)
      1 (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (hG0 _)]
        exact (hG1 _).trans (sub_le_self _ (hχ01 _).1))
  have hsub : (X ∩ U) \ goodPart X π D ⊆ F '' W := fun y hy ↦
    image_mono hW3 (hUe.superset hy.1)
  have h2 : ∀ y ∈ (X ∩ U) \ goodPart X π D, (1 : ℝ) = G (h y) := by
    rintro y ⟨hy, hyg⟩
    obtain ⟨w, hw, rfl⟩ := hUe.superset hy
    have h3 : χ (F w) = 0 := image_eq_zero_of_notMem_tsupport fun hs ↦ hyg ⟨hy.1, hχs _ hs⟩
    have h4 : f w = 1 := f.one_of_mem_closedBall (ball_subset_closedBall hw)
    simp only [hG, hF.leftInvOn w (hW3 hw), h3, h4, sub_zero, mul_one]
  have hm' : MeasurableSet ((X ∩ U) \ goodPart X π D) :=
    (hX.isClosed.measurableSet.inter hU.measurableSet).diff hX.measurableSet_goodPart
  calc ν.real ((X ∩ U) \ goodPart X π D) = ∫ _ in (X ∩ U) \ goodPart X π D, (1 : ℝ) ∂ν := by simp
    _ = ∫ y in (X ∩ U) \ goodPart X π D, G (h y) ∂ν := setIntegral_congr_fun hm' h2
    _ ≤ ∫ y in F '' W, G (h y) ∂ν := setIntegral_mono_set hi
        (Eventually.of_forall fun y ↦ hG0 _) (Eventually.of_forall hsub)

/-- The equilibrium measure has no mass outside the good part. -/
theorem IsEquilibriumOn.compl_goodPart_eq_zero (hν : IsEquilibriumOn n X K φ ν)
    (hX : IsCover X π D d) (hμ : IsNondegenerateOn X K μ) (hφ : Continuous φ)
    (hb : IsLocallyBoundedOn X K φ) : ν (goodPart X π D)ᶜ = 0 := by
  set R : Set (Cn m) := {y | ∃ (W : Set (Cn n)) (F : Cn n → Cn m) (h : Cn m → Cn n),
    IsHolChart X W F h ∧ y ∈ F '' W}
  have h1 : ν (R \ goodPart X π D) = 0 := by
    refine measure_null_of_locally_null _ ?_
    rintro _ ⟨⟨W, F, h, hF, w, hw, rfl⟩, -⟩
    obtain ⟨U, hU, hwU, h0⟩ := exists_measure_diff_eq_zero hν hX hμ hφ hb hF hw
    refine ⟨(R \ goodPart X π D) ∩ U, inter_mem_nhdsWithin _ (hU.mem_nhds hwU), ?_⟩
    refine measure_mono_null ?_ h0
    rintro y ⟨⟨⟨W', F', h', hF', w', hw', rfl⟩, hy⟩, hyU⟩
    exact ⟨⟨mem_of_chart hF' hw', hyU⟩, hy⟩
  refine measure_mono_null (fun y hy ↦ ?_) (measure_union_null h1 hν.singular)
  by_cases hyR : y ∈ R
  · exact Or.inl ⟨hyR, hy⟩
  · exact Or.inr hyR

/-! ### The lower bound for the Bergman measures of `(μ, φ)` -/

/-- Integrability of `h` for the Bergman measures of the weight `ψ + t h`. -/
private theorem integrable_mul_bergmanOn_add {ρ : Measure (Cn m)} {ψ h : Cn m → ℝ} {t R : ℝ}
    {k : ℕ} (ht : 0 < t) (hk : 1 ≤ k) (hh : Continuous h) (hR : ∀ y, -R ≤ h y)
    (ha : IsAdmissibleOn X ρ (fun y ↦ ψ y + t / 2 * h y) k)
    {e : Fin (polyDim X k) → MvPolynomial (Fin m) ℂ} (he : ∀ i, (e i).totalDegree ≤ k) :
    Integrable (fun y ↦ (h y + R) * bergmanOn (fun x ↦ ψ x + t * h x) k e y) ρ := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  set a : ℝ := k * (t / 2)
  have ha0 : 0 < a := by positivity
  have he' : (fun y ↦ (h y + R) * bergmanOn (fun x ↦ ψ x + t * h x) k e y) = fun y ↦
      ∑ i, (h y + R) * Real.exp (-(a * h y)) *
        (‖polyEval (e i) y‖ ^ 2 * Real.exp (-(k * (ψ y + t / 2 * h y)))) := by
    funext y
    have h1 : Real.exp (-(k * (ψ y + t * h y))) =
        Real.exp (-(a * h y)) * Real.exp (-(k * (ψ y + t / 2 * h y))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [bergmanOn, h1, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [he']
  refine integrable_finsetSum _ fun i _ ↦ (ha.integrable (e i) (he i)).bdd_mul
    (c := Real.exp (a * R) / a) (by fun_prop) (Eventually.of_forall fun y ↦ ?_)
  have h0 : 0 ≤ h y + R := by linarith [hR y]
  rw [Real.norm_of_nonneg (mul_nonneg h0 (Real.exp_pos _).le), le_div_iff₀ ha0]
  have h2 : a * (h y + R) ≤ Real.exp (a * (h y + R)) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  calc (h y + R) * Real.exp (-(a * h y)) * a
      = a * (h y + R) * Real.exp (-(a * h y)) := by ring
    _ ≤ Real.exp (a * (h y + R)) * Real.exp (-(a * h y)) := by gcongr
    _ = Real.exp (a * R) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- The Bergman function is nonnegative. -/
theorem bergmanOn_nonneg' {k N : ℕ} (ψ : Cn m → ℝ) (e : Fin N → MvPolynomial (Fin m) ℂ)
    (y : Cn m) : 0 ≤ bergmanOn ψ k e y :=
  mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Real.exp_pos _).le

/-- The integral of a function `f ≤ h + R` for the Bergman measure of `ψ + t h`. -/
private theorem integral_mul_bergmanOn_le {ρ : Measure (Cn m)} {ψ h : Cn m → ℝ} {t R : ℝ}
    {k : ℕ} (hXn : X.Nonempty) (ht : 0 < t) (hk : 1 ≤ k) (hh : Continuous h) (hR : ∀ y, -R ≤ h y)
    (ha : IsAdmissibleOn X ρ (fun y ↦ ψ y + t / 2 * h y) k)
    (ha' : IsAdmissibleOn X ρ (fun y ↦ ψ y + t * h y) k)
    {e : Fin (polyDim X k) → MvPolynomial (Fin m) ℂ}
    (he : IsONBOn X ρ (fun y ↦ ψ y + t * h y) k e) {f : Cn m → ℝ} (hf : Continuous f)
    (hf0 : ∀ y, 0 ≤ f y) (hfh : ∀ y, f y ≤ h y + R) {F : ℝ} (hfF : ∀ y, f y ≤ F) :
    (polyDim X k : ℝ)⁻¹ * ∫ y, f y * bergmanOn (fun x ↦ ψ x + t * h x) k e y ∂ρ - R ≤
      (polyDim X k : ℝ)⁻¹ * ∫ y, h y * bergmanOn (fun x ↦ ψ x + t * h x) k e y ∂ρ := by
  have hN : (0 : ℝ) < polyDim X k := Nat.cast_pos.2 (polyDim_pos hXn k)
  obtain ⟨hB, hB1⟩ := he.integral_bergmanOn ha'
  have h1 := integrable_mul_bergmanOn_add ht hk hh hR ha he.totalDegree_le
  have h2 : ∫ y, f y * bergmanOn (fun x ↦ ψ x + t * h x) k e y ∂ρ ≤
      ∫ y, (h y + R) * bergmanOn (fun x ↦ ψ x + t * h x) k e y ∂ρ :=
    integral_mono (hB.bdd_mul (c := F) hf.aestronglyMeasurable (Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (hf0 y)]; exact hfF y)) h1 fun y ↦
        mul_le_mul_of_nonneg_right (hfh y) (bergmanOn_nonneg' _ _ _)
  have h3 : ∫ y, h y * bergmanOn (fun x ↦ ψ x + t * h x) k e y ∂ρ =
      (∫ y, (h y + R) * bergmanOn (fun x ↦ ψ x + t * h x) k e y ∂ρ) - R * polyDim X k := by
    rw [← hB1, ← integral_const_mul, ← integral_sub h1 (hB.const_mul R)]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
  rw [h3, mul_sub, mul_left_comm, inv_mul_cancel₀ hN.ne', mul_one]
  gcongr

/-- The difference of the envelope and a function of the class is nonnegative and bounded. -/
private theorem exists_envelope_sub_le (hX : IsCover X π D d) (hμ : IsNondegenerateOn X K μ)
    (hφ : Continuous φ) (hb : IsLocallyBoundedOn X K φ) {v : Cn m → ℝ}
    (hv : v ∈ smoothClass K φ) : ∃ B : ℝ, ∀ y ∈ goodPart X π D ∪ K,
      0 ≤ envelope K φ y - v y ∧ envelope K φ y - v y ≤ B := by
  obtain ⟨C₁, hC₁⟩ := hv.2.2.1
  obtain ⟨C₂, hC₂⟩ := hX.exists_envelope_le hμ.isCompact hφ hb
  obtain ⟨M, hM⟩ := hμ.isCompact.exists_bound_of_continuousOn
    (hφ.sub hv.1.contDiff.continuous).continuousOn
  refine ⟨max (C₁ + C₂) M, fun y hy ↦ ⟨sub_nonneg.2 (hb.le_envelope hv ?_), ?_⟩⟩
  · exact hy.elim (fun h ↦ h.1) fun h ↦ hμ.subset h
  · rcases hy with hy | hy
    · linarith [hC₁ y, hC₂ y hy, le_max_left (C₁ + C₂) M]
    · have h1 : φ y - v y ≤ M := (Real.le_norm_self _).trans (hM y hy)
      have h2 := envelope_le_of_mem hμ.isCompact hφ hy
      linarith [le_max_right (C₁ + C₂) M]

/-- The lower bound, for fixed parameters. -/
private theorem eventually_le_integral_of_fixed (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    (hμ : IsNondegenerateOn X K μ) (hφ : Continuous φ) (hb : IsLocallyBoundedOn X K φ)
    (hBM : HasBernsteinMarkov μ K φ) {e : (k : ℕ) → Fin (polyDim X k) → MvPolynomial (Fin m) ℂ}
    (he : ∀ k, 1 ≤ k → IsONBOn X μ φ k (e k)) (hXn : X.Nonempty) {v h : Cn m → ℝ}
    (hv : v ∈ smoothClass K φ) (hh : IsSmoothPsh h) {B R : ℝ} (hB : 0 ≤ B)
    (hhB : HasLogGrowth B h) (hR : ∀ y, -R ≤ h y) {f : Cn m → ℝ} (hf : Continuous f)
    (hf0 : ∀ y, 0 ≤ f y) (hfh : ∀ y, f y ≤ h y + R) {F : ℝ} (hfF : ∀ y, f y ≤ F) {t ε η : ℝ}
    (ht : 0 < t) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop,
      (d : ℝ)⁻¹ * ∫ y, f y * liftDensity X π v y ∂lam - F * ((1 + t * B) ^ n - 1) - R -
          t⁻¹ * ((d : ℝ)⁻¹ * ∫ y, (envelope K φ y - v y) * liftDensity X π v y ∂lam) -
          2 * ε / t - η ≤
        (polyDim X k : ℝ)⁻¹ * ∫ y, h y * bergmanOn φ k (e k) y ∂μ := by
  have hd : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  obtain ⟨C₁, hC₁⟩ := hv.2.2.1
  have hpsh (s : ℝ) (hs : 0 ≤ s) : IsSmoothPsh fun y ↦ v y + s * h y := by
    simpa only [one_mul] using hv.1.combo hh zero_le_one hs
  have hlow (s : ℝ) (hs : 0 ≤ s) (y : Cn m) : logWeight y - (C₁ + s * R) ≤ v y + s * h y := by
    have := mul_le_mul_of_nonneg_left (hR y) hs
    linarith [hC₁ y]
  have hgr : HasLogGrowth (1 + t * B) fun y ↦ v y + t * h y := by
    obtain ⟨A₁, hA₁⟩ := hv.2.1
    obtain ⟨A₂, hA₂⟩ := hhB
    refine ⟨A₁ + t * A₂, fun y ↦ ?_⟩
    have := mul_le_mul_of_nonneg_left (hA₂ y) ht.le
    linarith [hA₁ y]
  have hL : 0 ≤ 1 + t * B := by positivity
  -- the density for `v + t h` is larger than that for `v`
  have hfb : ∀ y, |f y| ≤ F := fun y ↦ by rw [abs_of_nonneg (hf0 y)]; exact hfF y
  have hle : ∫ y, f y * liftDensity X π v y ∂lam ≤
      ∫ y, f y * liftDensity X π (fun x ↦ v x + t * h x) y ∂lam := by
    refine integral_mono_ae (integrable_mul_liftDensity hX hl hv.1 zero_le_one hv.2.1 hf hfb)
      (integrable_mul_liftDensity hX hl (hpsh t ht.le) hL hgr hf hfb) ?_
    filter_upwards [hl.ae_mem_goodPart] with y hy
    have hth : IsSmoothPsh fun y ↦ t * h y := by
      simpa only [zero_mul, zero_add] using hv.1.combo hh le_rfl ht.le
    exact mul_le_mul_of_nonneg_left (hX.liftDensity_le_add hv.1 hth hy) (hf0 y)
  obtain ⟨M, hM⟩ := exists_envelope_sub_le hX hμ hφ hb hv
  have hμX : μ Xᶜ = 0 := measure_mono_null (compl_subset_compl.2 hμ.subset) hμ.compl_eq_zero
  have hVm {ρ : Measure (Cn m)} (hρ : ρ Xᶜ = 0) :
      AEStronglyMeasurable (fun y ↦ envelope K φ y - v y) ρ :=
    (hb.aestronglyMeasurable_envelope hμ.isCompact hφ hρ).sub
      hv.1.contDiff.continuous.aestronglyMeasurable
  filter_upwards [hX.eventually_integral_sub_le hl hμ hφ hb hBM he hv hh hR ht hε
      (η := η / 3) (by positivity),
    hX.eventually_le_integral_bergmanOn hl hμ (hpsh t ht.le) ⟨_, hlow t ht.le⟩ hL hgr hε
      (c := fun k ↦ Real.exp (-(ε * k))) (fun k ↦ Real.exp_pos _) (fun k ↦ le_rfl) (f := f) (B := F)
      hf.aestronglyMeasurable hf.aestronglyMeasurable (fun y _ ↦ hf0 y) (fun y _ ↦ hfF y)
      (δ := η / 3) (by positivity),
    hX.eventually_integral_bergmanOn_le hl hμ hv.1 ⟨C₁, hC₁⟩ hv.2.1 hε
      (c := fun k ↦ Real.exp (-(ε * k))) (fun k ↦ Real.exp_pos _) (fun k ↦ le_rfl)
      (hVm (lam_compl_eq_zero hl)) (hVm hμX) (fun y hy ↦ (hM y hy).1) (fun y hy ↦ (hM y hy).2)
      (δ := t * (η / 3)) (by positivity),
    eventually_ge_atTop 1] with k h1 h2 h3 hk
  have hadm (s : ℝ) (hs : 0 ≤ s) := hX.isAdmissibleOn_refMeasure hl hμ
    (ψ := fun y ↦ v y + s * h y) (hpsh s hs).contDiff.continuous.aestronglyMeasurable
    (hpsh s hs).contDiff.continuous.aestronglyMeasurable (fun y _ ↦ hlow s hs y)
    (Real.exp_pos (-(ε * k))) k
  have hadm0 := hX.isAdmissibleOn_refMeasure hl hμ (ψ := v)
    hv.1.contDiff.continuous.aestronglyMeasurable hv.1.contDiff.continuous.aestronglyMeasurable
    (fun y _ ↦ hC₁ y) (Real.exp_pos (-(ε * k))) k
  obtain ⟨e₁, he₁⟩ := hadm0.exists_isONBOn
  obtain ⟨e₂, he₂⟩ := (hadm t ht.le).exists_isONBOn
  have h4 := integral_mul_bergmanOn_le hXn ht hk hh.contDiff.continuous hR
    (hadm (t / 2) (by positivity)) (hadm t ht.le) he₂ hf hf0 hfh hfF
  have h5 := h1 e₁ he₁ e₂ he₂
  have h6 := h2 e₂ he₂
  have h7 := mul_le_mul_of_nonneg_left (h3 e₁ he₁) (inv_pos.2 ht).le
  rw [mul_add, inv_mul_cancel_left₀ ht.ne'] at h7
  have h8 := mul_le_mul_of_nonneg_left hle hd
  linarith

/-- **Comparison with the Monge–Ampère measures** of an increasing sequence in the class with limit
the envelope, for `f ≤ h + R`: the limits `ε → 0`, `j → ∞` and `t → 0`. -/
theorem IsCover.eventually_eventually_le_integral (hX : IsCover X π D d)
    (hl : IsLift X π D d lam) (hμ : IsNondegenerateOn X K μ) (hφ : Continuous φ)
    (hb : IsLocallyBoundedOn X K φ) (hBM : HasBernsteinMarkov μ K φ)
    {e : (k : ℕ) → Fin (polyDim X k) → MvPolynomial (Fin m) ℂ}
    (he : ∀ k, 1 ≤ k → IsONBOn X μ φ k (e k)) (hXn : X.Nonempty) {v : ℕ → Cn m → ℝ}
    (hv : ∀ j, v j ∈ smoothClass K φ) (hvm : ∀ y, Monotone fun j ↦ v j y)
    (hlim : ∀ᵐ y ∂lam, Tendsto (fun j ↦ v j y) atTop (𝓝 (envelope K φ y))) {h : Cn m → ℝ}
    (hh : IsSmoothPsh h) {B R : ℝ} (hB : 0 ≤ B) (hhB : HasLogGrowth B h) (hR : ∀ y, -R ≤ h y)
    {f : Cn m → ℝ} (hf : Continuous f) (hf0 : ∀ y, 0 ≤ f y) (hfh : ∀ y, f y ≤ h y + R) {F : ℝ}
    (hfF : ∀ y, f y ≤ F) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
      (d : ℝ)⁻¹ * ∫ y, f y * liftDensity X π (v j) y ∂lam - R - δ ≤
        (polyDim X k : ℝ)⁻¹ * ∫ y, h y * bergmanOn φ k (e k) y ∂μ := by
  -- the choice of `t`
  obtain ⟨t, ht, htF⟩ : ∃ t > 0, F * ((1 + t * B) ^ n - 1) < δ / 4 := by
    have h1 : Tendsto (fun t : ℝ ↦ F * ((1 + t * B) ^ n - 1)) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Continuous fun t : ℝ ↦ F * ((1 + t * B) ^ n - 1) := by fun_prop
      simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ((h1.eventually_lt_const (by positivity : 0 < δ / 4)).and
      self_mem_nhdsWithin).exists.imp fun t ht ↦ ⟨ht.2, ht.1⟩
  -- the choice of `j`
  have h2 := ((hX.tendsto_integral_envelope_sub hl hμ hφ hb hv hvm hlim).const_mul
    (d : ℝ)⁻¹).const_mul t⁻¹
  rw [mul_zero, mul_zero] at h2
  filter_upwards [h2.eventually_lt_const (by positivity : 0 < δ / 4)] with j hj
  filter_upwards [eventually_le_integral_of_fixed hX hl hμ hφ hb hBM he hXn (hv j) hh hB hhB hR
    hf hf0 hfh hfF ht (ε := t * δ / 8) (η := δ / 4) (by positivity) (by positivity)] with k hk
  have h3 : 2 * (t * δ / 8) / t = δ / 4 := by
    field_simp
    norm_num
  rw [h3] at hk
  linarith

/-- The lower bound for a cut-off `f ≤ h + R` of the good part. -/
private theorem eventually_le_integral_of_cutoff (hν : IsEquilibriumOn n X K φ ν)
    (hX : IsCover X π D d) (hμ : IsNondegenerateOn X K μ) (hφ : Continuous φ)
    (hb : IsLocallyBoundedOn X K φ) (hBM : HasBernsteinMarkov μ K φ)
    {e : (k : ℕ) → Fin (polyDim X k) → MvPolynomial (Fin m) ℂ}
    (he : ∀ k, 1 ≤ k → IsONBOn X μ φ k (e k)) (hXn : X.Nonempty) {h : Cn m → ℝ}
    (hh : IsSmoothPsh h) {B R : ℝ} (hB : 0 ≤ B) (hhB : HasLogGrowth B h) (hR : ∀ y, -R ≤ h y)
    {f : Cn m → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfs : ∀ y ∈ tsupport f, polyEval D (π y) ≠ 0) (hf0 : ∀ y, 0 ≤ f y)
    (hfh : ∀ y, f y ≤ h y + R) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, (d : ℝ)⁻¹ * ∫ y in goodPart X π D, f y ∂ν - R - δ ≤
      (polyDim X k : ℝ)⁻¹ * ∫ y, h y * bergmanOn φ k (e k) y ∂μ := by
  obtain ⟨lam, hl⟩ := hX.exists_isLift
  obtain ⟨v, hv, hvm, hlim'⟩ := hb.exists_monotone_tendsto hμ.isCompact hφ
  have hlim : ∀ᵐ y ∂lam, Tendsto (fun j ↦ v j y) atTop (𝓝 (envelope K φ y)) :=
    hl.ae_mem_goodPart.mono fun y hy ↦ hlim' y hy.1
  obtain ⟨F, hF⟩ := hf.continuous.bounded_above_of_compact_support hfc
  have h1 := (hν.tendsto_integral_liftDensity hX hl hμ.isCompact hφ hb hv hvm hlim hf hfc
    hfs).const_mul (d : ℝ)⁻¹
  obtain ⟨j, hj1, hj2⟩ := ((h1.eventually_const_lt (sub_lt_self _ (half_pos hδ))).and
    (hX.eventually_eventually_le_integral hl hμ hφ hb hBM he hXn hv hvm hlim hh hB hhB hR
      hf.continuous hf0 hfh (fun y ↦ (Real.le_norm_self _).trans (hF y)) (half_pos hδ))).exists
  filter_upwards [hj2] with k hk
  linarith

/-- Cut-offs of the good part recover the integral. -/
private theorem exists_cutoff_goodPart (hX : IsCover X π D d) {G : Cn m → ℝ}
    (hG : Integrable G ν) (hG0 : ∀ y, 0 ≤ G y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ χ : Cn m → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ y ∈ tsupport χ, polyEval D (π y) ≠ 0) ∧ (∀ y, χ y ∈ Icc (0 : ℝ) 1) ∧
        ∫ y in goodPart X π D, G y ∂ν - δ ≤ ∫ y in goodPart X π D, χ y * G y ∂ν := by
  set S : ℕ → Set (Cn m) := fun j ↦ {y | y ∈ goodPart X π D ∧ exhaustion π D y ≤ j}
  have hSc (j : ℕ) : IsCompact (S j) := hX.isCompact_exhaustion_le j
  have hSU : ⋃ j, S j = goodPart X π D := by
    refine Subset.antisymm (iUnion_subset fun j y hy ↦ hy.1) fun y hy ↦ ?_
    obtain ⟨j, hj⟩ := exists_nat_ge (exhaustion π D y)
    exact mem_iUnion.2 ⟨j, hy, hj⟩
  have ht := tendsto_setIntegral_of_monotone (μ := ν) (f := G) (s := S)
    (fun j ↦ (hSc j).isClosed.measurableSet)
    (fun i j hij y hy ↦ ⟨hy.1, hy.2.trans (Nat.cast_le.2 hij)⟩) hG.integrableOn
  rw [hSU] at ht
  obtain ⟨j, hj⟩ := (ht.eventually_const_lt (sub_lt_self _ hδ)).exists
  obtain ⟨χ, hχ, hχc, hχs, hχ01, hχ1⟩ := exists_contDiff_cutoff (hSc j)
    ((isOpen_ne.preimage (continuous_polyEval D)).preimage π.continuous) fun y hy ↦ hy.1.2
  refine ⟨χ, hχ, hχc, hχs, hχ01, hj.le.trans ?_⟩
  rw [setIntegral_congr_fun (g := fun y ↦ χ y * G y) (hSc j).isClosed.measurableSet
    fun y hy ↦ by simp only [hχ1 y hy, one_mul]]
  refine setIntegral_mono_set ?_ (Eventually.of_forall fun y ↦ mul_nonneg (hχ01 y).1 (hG0 y))
    (Eventually.of_forall fun y (hy : y ∈ S j) ↦ hy.1)
  refine (hG.bdd_mul (c := 1) hχ.continuous.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)).integrableOn
  rw [Real.norm_of_nonneg (hχ01 y).1]
  exact (hχ01 y).2

/-- The lower bound for the smooth functions `g` with compact support in `ℝᵐ`. -/
private theorem eventually_le_integral_reCn (hν : IsEquilibriumOn n X K φ ν)
    (hX : IsCover X π D d) (hμ : IsNondegenerateOn X K μ) (hKr : K ⊆ range toCn)
    (hφ : Continuous φ) (hb : IsLocallyBoundedOn X K φ) (hBM : HasBernsteinMarkov μ K φ)
    {e : (k : ℕ) → Fin (polyDim X k) → MvPolynomial (Fin m) ℂ}
    (he : ∀ k, 1 ≤ k → IsONBOn X μ φ k (e k)) (hXn : X.Nonempty)
    (hνr : ν (range toCn)ᶜ = 0) {g : Rn m → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    {R : ℝ} (hR : ∀ x, |g x| ≤ R) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, (d : ℝ)⁻¹ * ∫ y in goodPart X π D, (g (reCn y) + R) ∂ν - R - δ ≤
      (polyDim X k : ℝ)⁻¹ * ∫ y, g (reCn y) * bergmanOn φ k (e k) y ∂μ := by
  have := hν.isFiniteMeasure
  obtain ⟨r, hr⟩ := hμ.isCompact.isBounded.subset_closedBall (0 : Cn m)
  obtain ⟨h, B, hhs, hB0, hhB, hhR, hheq, hhge⟩ := exists_isSmoothPsh_extension hg hgc hR r
  have hG : Integrable (fun y : Cn m ↦ g (reCn y) + R) ν :=
    (Integrable.of_bound (hg.continuous.comp reCn.continuous).aestronglyMeasurable R
      (Eventually.of_forall fun y ↦ hR _)).add (integrable_const R)
  have hG0 (y : Cn m) : 0 ≤ g (reCn y) + R := by linarith [neg_le_of_abs_le (hR (reCn y))]
  obtain ⟨χ, hχ, hχc, hχs, hχ01, hχle⟩ := exists_cutoff_goodPart hX hG hG0 (half_pos hδ)
  have hh0 (y : Cn m) : 0 ≤ h y + R := by linarith [hhR y]
  have hf : ContDiff ℝ ∞ fun y ↦ χ y * (h y + R) := hχ.mul (hhs.contDiff.add contDiff_const)
  have hfc : HasCompactSupport fun y ↦ χ y * (h y + R) := hχc.mul_right
  have hle : ∫ y in goodPart X π D, χ y * (g (reCn y) + R) ∂ν ≤
      ∫ y in goodPart X π D, χ y * (h y + R) ∂ν := by
    refine setIntegral_mono_ae ?_ (hf.continuous.integrable_of_hasCompactSupport hfc).integrableOn
      ?_
    · refine (hG.bdd_mul (c := 1) hχ.continuous.aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)).integrableOn
      rw [Real.norm_of_nonneg (hχ01 y).1]
      exact (hχ01 y).2
    · filter_upwards [(mem_ae_iff.2 hνr : ∀ᵐ y ∂ν, y ∈ range (toCn : Rn m → Cn m))] with y hy
      obtain ⟨x, rfl⟩ := hy
      rw [reCn_toCn]
      exact mul_le_mul_of_nonneg_left (by linarith [hhge x]) (hχ01 _).1
  filter_upwards [eventually_le_integral_of_cutoff hν hX hμ hφ hb hBM he hXn hhs hB0 hhB hhR hf
    hfc (fun y hy ↦ hχs y (tsupport_mul_subset_left hy)) (fun y ↦ mul_nonneg (hχ01 y).1 (hh0 y))
    (fun y ↦ mul_le_of_le_one_left (hh0 y) (hχ01 y).2) (half_pos hδ)] with k hk
  have heq : ∫ y, h y * bergmanOn φ k (e k) y ∂μ =
      ∫ y, g (reCn y) * bergmanOn φ k (e k) y ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [(mem_ae_iff.2 hμ.compl_eq_zero : ∀ᵐ y ∂μ, y ∈ K)] with y hy
    obtain ⟨x, rfl⟩ := hKr hy
    have hx : ‖x‖ ≤ r := by
      have h1 := mem_closedBall_zero_iff.1 (hr hy)
      rwa [show ‖toCn x‖ = ‖x‖ by simp [EuclideanSpace.norm_eq, toCn]] at h1
    rw [reCn_toCn, hheq x hx]
  rw [heq] at hk
  have hd1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.2 hX.one_le)
  have hd0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  have h1 := mul_le_mul_of_nonneg_left (hχle.trans hle) hd0
  rw [mul_sub] at h1
  have h2 := mul_le_mul_of_nonneg_right hd1 (half_pos hδ).le
  linarith

/-! ### The theorem -/

/-- The equilibrium measure has mass `d`. -/
theorem measureReal_univ_eq (hν : IsEquilibriumOn n X K φ ν)
    (hX : IsCover X π D d) (hμ : IsNondegenerateOn X K μ) (hKr : K ⊆ range toCn)
    (hφ : Continuous φ) (hb : IsLocallyBoundedOn X K φ) (hBM : HasBernsteinMarkov μ K φ)
    {e : (k : ℕ) → Fin (polyDim X k) → MvPolynomial (Fin m) ℂ}
    (he : ∀ k, 1 ≤ k → IsONBOn X μ φ k (e k)) (hXn : X.Nonempty)
    (hνr : ν (range toCn)ᶜ = 0) : ν.real univ = d := by
  have := hν.isFiniteMeasure
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 hX.one_le
  have h0 := hν.compl_goodPart_eq_zero hX hμ hφ hb
  have h1 : ν.real univ = ν.real (goodPart X π D) := by
    rw [← measureReal_add_measureReal_compl hX.measurableSet_goodPart, measureReal_def ν (_)ᶜ, h0,
      ENNReal.toReal_zero, add_zero]
  rw [h1]
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
    (hν.le_measureReal_goodPart hX hμ hφ hb)
  obtain ⟨k, hk⟩ := (eventually_le_integral_reCn hν hX hμ hKr hφ hb hBM he hXn hνr (g := 0)
    contDiff_const HasCompactSupport.zero (R := 1) (by simp) (div_pos hδ hd)).exists
  simp only [Pi.zero_apply, zero_mul, zero_add, integral_zero, mul_zero, integral_const,
    smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at hk
  have h2 := mul_le_mul_of_nonneg_left hk hd.le
  rw [mul_zero, mul_sub, mul_sub, mul_inv_cancel_left₀ hd.ne', mul_one, mul_div_cancel₀ _ hd.ne']
    at h2
  linarith

/-- The convergence for the smooth functions with compact support in `ℝᵐ`. -/
private theorem tendsto_integral_reCn (hν : IsEquilibriumOn n X K φ ν)
    (hX : IsCover X π D d) (hμ : IsNondegenerateOn X K μ) (hKr : K ⊆ range toCn)
    (hφ : Continuous φ) (hb : IsLocallyBoundedOn X K φ) (hBM : HasBernsteinMarkov μ K φ)
    {e : (k : ℕ) → Fin (polyDim X k) → MvPolynomial (Fin m) ℂ}
    (he : ∀ k, 1 ≤ k → IsONBOn X μ φ k (e k)) (hXn : X.Nonempty)
    (hνr : ν (range toCn)ᶜ = 0) {g : Rn m → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) :
    Tendsto (fun k ↦ (polyDim X k : ℝ)⁻¹ * ∫ y, g (reCn y) * bergmanOn φ k (e k) y ∂μ) atTop
      (𝓝 ((ν.real univ)⁻¹ * ∫ y, g (reCn y) ∂ν)) := by
  have := hν.isFiniteMeasure
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 hX.one_le
  have hmass := measureReal_univ_eq hν hX hμ hKr hφ hb hBM he hXn hνr
  obtain ⟨R, hR⟩ := hg.continuous.bounded_above_of_compact_support hgc
  -- the lower bound for `g` and `-g`
  have key {g : Rn m → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
      (hR : ∀ x, |g x| ≤ R) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ k : ℕ in atTop,
        (d : ℝ)⁻¹ * ∫ y, g (reCn y) ∂ν - δ ≤
          (polyDim X k : ℝ)⁻¹ * ∫ y, g (reCn y) * bergmanOn φ k (e k) y ∂μ := by
    filter_upwards [eventually_le_integral_reCn hν hX hμ hKr hφ hb hBM he hXn hνr hg hgc hR hδ]
      with k hk
    have hi : Integrable (fun y : Cn m ↦ g (reCn y)) ν :=
      Integrable.of_bound (hg.continuous.comp reCn.continuous).aestronglyMeasurable R
        (Eventually.of_forall fun y ↦ hR _)
    rw [Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 (hν.compl_goodPart_eq_zero hX hμ hφ hb) :
      ∀ᵐ y ∂ν, y ∈ goodPart X π D), integral_add hi (integrable_const R), integral_const, hmass,
      smul_eq_mul, mul_add, inv_mul_cancel_left₀ hd.ne'] at hk
    linarith
  rw [hmass, Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [key hg hgc hR (half_pos hδ),
    key (g := -g) hg.neg (hgc.comp_left neg_zero) (fun x ↦ by simpa using hR x) (half_pos hδ)]
    with k h1 h2
  simp only [Pi.neg_apply, neg_mul, integral_neg, mul_neg] at h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The equilibrium measure is carried by `K`. -/
private theorem measure_compl_eq_zero (hν : IsEquilibriumOn n X K φ ν)
    (hX : IsCover X π D d) (hμ : IsNondegenerateOn X K μ) (hKr : K ⊆ range toCn)
    (hφ : Continuous φ) (hb : IsLocallyBoundedOn X K φ) (hBM : HasBernsteinMarkov μ K φ)
    {e : (k : ℕ) → Fin (polyDim X k) → MvPolynomial (Fin m) ℂ}
    (he : ∀ k, 1 ≤ k → IsONBOn X μ φ k (e k)) (hXn : X.Nonempty)
    (hνr : ν (range toCn)ᶜ = 0) : ν Kᶜ = 0 := by
  have := hν.isFiniteMeasure
  have hmass := measureReal_univ_eq hν hX hμ hKr hφ hb hBM he hXn hνr
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 hX.one_le
  have hO : IsOpen ((toCn : Rn m → Cn m) ⁻¹' K)ᶜ :=
    (hμ.isCompact.isClosed.preimage continuous_toCn).isOpen_compl
  have h1 : ν (reCn ⁻¹' ((toCn : Rn m → Cn m) ⁻¹' K)ᶜ) = 0 := by
    refine measure_null_of_locally_null _ fun y hy ↦ ?_
    obtain ⟨g, hgs, hgc, hg, hg01, hg1⟩ :=
      exists_contDiff_tsupport_subset (n := ⊤) (hO.mem_nhds hy)
    have h2 := tendsto_integral_reCn hν hX hμ hKr hφ hb hBM he hXn hνr hg hgc
    have h3 (k : ℕ) : ∫ y, g (reCn y) * bergmanOn φ k (e k) y ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [(mem_ae_iff.2 hμ.compl_eq_zero : ∀ᵐ y ∂μ, y ∈ K)] with z hz
      obtain ⟨x, rfl⟩ := hKr hz
      rw [reCn_toCn, image_eq_zero_of_notMem_tsupport fun hs ↦ hgs hs hz, zero_mul, Pi.zero_apply]
    simp only [h3, mul_zero, hmass] at h2
    have h4 : ∫ y, g (reCn y) ∂ν = 0 := by
      have h5 := tendsto_nhds_unique h2 tendsto_const_nhds
      exact (mul_eq_zero.1 h5).resolve_left (inv_pos.2 hd).ne'
    have hgc' : Continuous fun y : Cn m ↦ g (reCn y) := hg.continuous.comp reCn.continuous
    have hg0 : ∀ x, 0 ≤ g x := fun x ↦ (hg01 (mem_range_self x)).1
    rw [integral_eq_zero_iff_of_nonneg (fun y ↦ hg0 _)
      (Integrable.of_bound hgc'.aestronglyMeasurable 1 (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (hg0 _)]
        exact (hg01 (mem_range_self _)).2))] at h4
    refine ⟨{z | g (reCn z) ≠ 0}, mem_nhdsWithin_of_mem_nhds
      ((isOpen_ne.preimage hgc').mem_nhds ?_), h4⟩
    simp [hg1]
  refine measure_mono_null (fun y hy ↦ ?_) (measure_union_null h1 hνr)
  by_cases hyr : y ∈ range (toCn : Rn m → Cn m)
  · obtain ⟨x, rfl⟩ := hyr
    exact Or.inl (by simpa using hy)
  · exact Or.inr hyr

/-- **Theorem of Berman, Boucksom and Witt Nyström on a variety.** Let `μ` be a finite nondegenerate
measure on a compact set `K` of real points of `X`, with the Bernstein–Markov property for the
continuous weight `φ`, and let the envelope be locally bounded on `X`. Then the equilibrium measure
is carried by `K`, and the normalized Bergman measures converge to it after normalization. -/
theorem tendsto_bergmanOn (hX : IsCover X π D d) (hμ : IsNondegenerateOn X K μ)
    (hKr : K ⊆ range toCn) (hφ : Continuous φ) (hb : IsLocallyBoundedOn X K φ)
    (hBM : HasBernsteinMarkov μ K φ) {e : (k : ℕ) → Fin (polyDim X k) → MvPolynomial (Fin m) ℂ}
    (he : ∀ k, 1 ≤ k → IsONBOn X μ φ k (e k)) (hν : IsEquilibriumOn n X K φ ν)
    (hνr : ν (range toCn)ᶜ = 0) :
    ν Kᶜ = 0 ∧ ∀ f : Cn m → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun k ↦ (polyDim X k : ℝ)⁻¹ * ∫ y, f y * bergmanOn φ k (e k) y ∂μ) atTop
        (𝓝 ((ν.real univ)⁻¹ * ∫ y, f y ∂ν)) := by
  have := hν.isFiniteMeasure
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 hX.one_le
  have hgood := hν.le_measureReal_goodPart hX hμ hφ hb
  have hXn : X.Nonempty := by
    by_contra h0
    have h1 : goodPart X π D = ∅ := by
      rw [goodPart, not_nonempty_iff_eq_empty.1 h0]
      simp
    rw [h1, measureReal_empty] at hgood
    linarith
  have hmass := measureReal_univ_eq hν hX hμ hKr hφ hb hBM he hXn hνr
  have : NeZero ν := ⟨fun h0 ↦ hd.ne (by rw [← hmass, h0, measureReal_zero_apply])⟩
  refine ⟨measure_compl_eq_zero hν hX hμ hKr hφ hb hBM he hXn hνr, fun f hf hfc ↦ ?_⟩
  have hint (g : Cn m → ℝ) : ∫ y, g y ∂((ν univ)⁻¹ • ν) = (ν.real univ)⁻¹ * ∫ y, g y ∂ν := by
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, measureReal_def]
  rw [← hint f]
  refine tendsto_of_tendsto_comp_reCn (ν := (ν univ)⁻¹ • ν) (B := fun k ↦ bergmanOn φ k (e k))
    (N := fun k ↦ (polyDim X k : ℝ)) ?_ ?_ (fun k ↦ Nat.cast_pos.2 (polyDim_pos hXn k))
    (fun k y ↦ bergmanOn_nonneg' φ (e k) y)
    (fun k hk ↦ (he k hk).integral_bergmanOn (hμ.isAdmissibleOn hφ k)) (fun g hg hgc ↦ ?_) hf hfc
  · filter_upwards [(mem_ae_iff.2 hμ.compl_eq_zero : ∀ᵐ y ∂μ, y ∈ K)] with y hy using hKr hy
  · exact Measure.ae_smul_measure (mem_ae_iff.2 hνr) _
  · rw [hint]
    exact tendsto_integral_reCn hν hX hμ hKr hφ hb hBM he hXn hνr hg hgc

end Pluripotential
