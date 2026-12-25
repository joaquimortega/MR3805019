/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Variety.LocallyBounded
public import RealSampling.Estimates.Kernel
public import RealSampling.Extremal.Proposition7
public import RealSampling.Variety.Convergence
public import RealSampling.Variety.Existence

/-!
# The equilibrium measure of a compact smooth variety

For a compact smooth submanifold `M` of dimension `n` that lies in an algebraic set of the same
dimension, the equilibrium measure exists and is unique (`existsUnique_isEquilibriumMeasure`). The
complexification `X` may be singular, also at points of `M`, and reducible. The complex charts of
`M` are immersions into `X`, so `X` is a branched covering of `ℂⁿ` (`exists_isRegularChart`); the
functions of the Lelong class are bounded near the regular points of `M` by the Bernstein–Walsh
inequality in the charts, and this bound propagates to all of `X`
(`exists_forall_lelongBelow_le`). See `blueprint/M19_CompactSmooth.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

/-- The open polydisc of radius `ρ`. -/
private def openPoly (n : ℕ) (ρ : ℝ) : Set (Cn n) := {z | ∀ i, ‖z i‖ < ρ}

private lemma isOpen_openPoly (n : ℕ) (ρ : ℝ) : IsOpen (openPoly n ρ) := by
  have : openPoly n ρ = ⋂ i, {z : Cn n | ‖z i‖ < ρ} := by
    ext
    simp [openPoly]
  rw [this]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (by fun_prop) continuous_const

/-- A complex chart of `M` is an immersion into the complexification. -/
private lemma IsComplexChart.isImmersedIn {a : Rn m} {ρ : ℝ} (hρ : 0 < ρ) {P : Rn m →L[ℝ] Rn n}
    {g : Rn n → Rn m} {G : Cn n → Cn m} (h : IsComplexChart M a ρ P g G) :
    Pluripotential.IsImmersedIn (complexification M) (openPoly n ρ) G := by
  have hsub : openPoly n ρ ⊆ polydisc n ρ := fun z hz i ↦ (hz i).le
  refine ⟨isOpen_openPoly n ρ, fun z hz ↦
    (h.analyticOnNhd z (hsub hz)).differentiableAt.differentiableWithinAt, fun z hz ↦ ?_,
    fun z hz p hp ↦ ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
    ext i
    have hd := (h.analyticOnNhd z (hsub hz)).differentiableAt.hasFDerivAt
    have h1 : HasFDerivAt
        (fun z : Cn n ↦ ∑ j, (P (EuclideanSpace.single j 1) i : ℂ) * (G z j - a j))
        (∑ j, (P (EuclideanSpace.single j 1) i : ℂ) •
          ((EuclideanSpace.proj j : Cn m →L[ℂ] ℂ).comp (fderiv ℂ G z))) z := by
      refine HasFDerivAt.fun_sum fun j _ ↦ ((HasFDerivAt.sub_const _ ?_).const_mul _)
      exact (EuclideanSpace.proj (𝕜 := ℂ) j : Cn m →L[ℂ] ℂ).hasFDerivAt.comp z hd
    have h2 : HasFDerivAt (fun z : Cn n ↦ z i) (EuclideanSpace.proj i : Cn n →L[ℂ] ℂ) z :=
      (EuclideanSpace.proj (𝕜 := ℂ) i : Cn n →L[ℂ] ℂ).hasFDerivAt
    have h3 := (h2.congr_of_eventuallyEq (by
      filter_upwards [(isOpen_openPoly n ρ).mem_nhds hz] with z' hz'
      exact h.proj_complex (hsub hz') i)).unique h1
    have h4 := congrArg (fun A : Cn n →L[ℂ] ℂ ↦ A w) h3
    simpa [hw] using h4
  · refine eqOn_zero_polydisc_of_real (R := fun w ↦ cEval p (G w)) hρ
      (fun w hw ↦ analyticAt_cEval (h.analyticOnNhd w hw) p) (fun u hu ↦ ?_) z (hsub hz)
    rw [h.real u hu, cEval_toCn, hp _ (h.mem u hu), Complex.ofReal_zero]

/-- The zeros of `D ∘ π` do not contain the real points of a chart near its center. -/
private lemma IsComplexChart.exists_polyEval_ne_zero {a : Rn m} {ρ r : ℝ} (hr : 0 < r)
    (hrρ : r ≤ ρ) {P : Rn m →L[ℝ] Rn n} {g : Rn n → Rn m} {G : Cn n → Cn m}
    (h : IsComplexChart M a ρ P g G) {π : Cn m →L[ℂ] Cn n} {D : MvPolynomial (Fin n) ℂ}
    (hnull : volume {w | w ∈ openPoly n ρ ∧ Pluripotential.polyEval D (π (G w)) = 0} = 0) :
    ∃ u ∈ cube n r, Pluripotential.polyEval D (π (G (toCn u))) ≠ 0 := by
  by_contra! hcon
  have h1 := eqOn_zero_polydisc_of_real (R := fun w ↦ Pluripotential.polyEval D (π (G w))) hr
    (fun w hw ↦ by
      have h2 := h.analyticOnNhd w fun i ↦ (hw i).trans hrρ
      exact AnalyticAt.aeval_mvPolynomial (fun i ↦
        ((EuclideanSpace.proj (𝕜 := ℂ) i : Cn n →L[ℂ] ℂ).comp π).analyticAt _ |>.comp h2) D) hcon
  refine ((isOpen_openPoly n r).measure_pos volume ⟨0, fun i ↦ by simpa using hr⟩).ne'
    (measure_mono_null (fun w (hw : w ∈ openPoly n r) ↦ ?_) hnull)
  exact ⟨fun i ↦ (hw i).trans_le hrρ, h1 w fun i ↦ (hw i).le⟩

/-- The complexification of a compact smooth variety is a branched covering of `ℂⁿ`, and the good
points of `M` are dense in `M`. -/
private lemma exists_isCover_of_isSmoothSubmanifold (hM : IsCompact M) (hMne : M.Nonempty)
    (hs : IsSmoothSubmanifold n M) (ha : HasAlgebraicDimLE n M) :
    ∃ (π : Cn m →L[ℂ] Cn n) (D : MvPolynomial (Fin n) ℂ) (d : ℕ),
      Pluripotential.IsCover (complexification M) π D d ∧
      toCn '' M ⊆ closure (toCn '' M ∩ Pluripotential.goodPart (complexification M) π D) := by
  obtain ⟨ρ, hρ, -, hch⟩ := exists_complexChart hM hs ha
  obtain ⟨C, hC⟩ := hasAlgebraicDimLE_iff.1 ha
  obtain ⟨a₀, ha₀⟩ := id hMne
  obtain ⟨P₀, g₀, G₀, h₀⟩ := hch a₀ ha₀
  have him {a P g G} (h : IsComplexChart (n := n) M a ρ P g G) := h.isImmersedIn hρ
  have hdim (k : ℕ) : Pluripotential.polyDim (toCn '' M) k = dimPoly M k := by
    rw [← polyDim_complexification, complexification_eq_zariskiHull,
      Pluripotential.polyDim_zariskiHull]
  have h0ρ : (0 : Cn n) ∈ openPoly n ρ := fun i ↦ by simpa using hρ
  simp only [complexification_eq_zariskiHull] at him ⊢
  obtain ⟨π, D, d, hX, hnull⟩ := Pluripotential.exists_isCover_of_isImmersedIn (n := n)
    (hMne.image toCn) ⟨C, fun k hk ↦ by rw [hdim]; exact hC k hk⟩ (him h₀) ⟨0, h0ρ⟩
  refine ⟨π, D, d, hX, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨P, g, G, h⟩ := hch a ha
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  set r := min ρ (ε / (4 * (n + 1)))
  have hr : 0 < r := lt_min hρ (by positivity)
  obtain ⟨u, hu, hDu⟩ :=
    h.exists_polyEval_ne_zero hr (min_le_left _ _) (hnull _ _ (him h))
  have huρ : u ∈ cube n ρ := fun i ↦ (hu i).trans (min_le_left _ _)
  have h0 : (0 : Rn n) ∈ cube n ρ := fun i ↦ by simpa using hρ.le
  rw [h.real u huρ] at hDu
  refine ⟨toCn (g u), ⟨mem_image_of_mem _ (h.mem u huρ), ?_, hDu⟩, ?_⟩
  · exact fun p hp ↦ hp _ (mem_image_of_mem _ (h.mem u huρ))
  · have h1 : dist (toCn a) (toCn (g u)) = dist (g u) (g 0) := by
      rw [h.map_zero, dist_comm, dist_eq_norm, dist_eq_norm, ← norm_toCn]
      congr 1
      ext i
      simp [toCn]
    have h2 := h.dist_le u huρ 0 h0
    have h3 : ‖u‖ ≤ (n + 1) * r := norm_le_succ_mul hr.le hu
    have h4 : (n + 1) * r ≤ ε / 4 := by
      calc (n + 1) * r ≤ (n + 1) * (ε / (4 * (n + 1))) := by gcongr; exact min_le_right _ _
        _ = ε / 4 := by field_simp
    rw [dist_zero_right] at h2
    rw [h1]
    linarith

/-- The complexification of a compact smooth variety has a regular chart of dimension `n`. -/
theorem exists_isRegularChart (hM : IsCompact M) (hMne : M.Nonempty) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) :
    ∃ (W : Set (Cn n)) (F : Cn n → Cn m) (h : Cn m → Cn n),
      IsRegularChart (complexification M) W F h ∧ W.Nonempty := by
  obtain ⟨π, D, d, hX, -⟩ := exists_isCover_of_isSmoothSubmanifold hM hMne hs ha
  obtain ⟨y, hy, -⟩ := hX.exists_mem_goodPart 0 one_pos
  obtain ⟨r, σ, i, hσ, hb, -⟩ := hX.exists_sheet hy
  exact ⟨_, _, _, isRegularChart_of_isHolChart (hσ.isHolChart i), ⟨_, hb⟩⟩

/-- An immersed piece through a good point of a covering contains a neighbourhood of the point. -/
private lemma exists_mem_nhds_subset_image {X : Set (Cn m)} {π : Cn m →L[ℂ] Cn n}
    {D : MvPolynomial (Fin n) ℂ} {d : ℕ} (hX : Pluripotential.IsCover X π D d) {W : Set (Cn n)}
    {G : Cn n → Cn m} (him : Pluripotential.IsImmersedIn X W G) {z₀ : Cn n} (h0 : z₀ ∈ W)
    (hG : AnalyticAt ℂ G z₀) (hg : G z₀ ∈ Pluripotential.goodPart X π D) {V : Set (Cn n)}
    (hV : V ∈ 𝓝 z₀) : ∃ U ∈ 𝓝 (G z₀), ∀ x ∈ U ∩ X, ∃ z ∈ V, G z = x := by
  obtain ⟨R, σ, i, hσ, hyb, hi⟩ := hX.exists_sheet hg
  obtain ⟨O, hO, hσO⟩ := (hσ.isHolChart i).exists_isOpen
  have hyO : G z₀ ∈ O := (hσO.subset ⟨_, hyb, hi⟩).2
  have hGσ : ∀ᶠ z in 𝓝 z₀, G z = σ i (π (G z)) := by
    filter_upwards [him.isOpen.mem_nhds h0,
      hG.continuousAt.preimage_mem_nhds (hO.mem_nhds hyO)] with z hz hz'
    obtain ⟨w, hw, hwz⟩ := hσO.superset ⟨him.mapsTo hz, hz'⟩
    rw [← hwz, hσ.proj i w hw]
  set ψ : Cn n → Cn n := fun z ↦ π (G z)
  have hψ : HasStrictFDerivAt ψ (π.comp (fderiv ℂ G z₀)) z₀ :=
    π.hasStrictFDerivAt.comp z₀ hG.hasStrictFDerivAt
  have hinj : Function.Injective (π.comp (fderiv ℂ G z₀)) := by
    have h1 : DifferentiableAt ℂ (σ i) (ψ z₀) :=
      (hσ.differentiableOn i).differentiableAt (isOpen_ball.mem_nhds hyb)
    have h3 := ((h1.hasFDerivAt.comp z₀ hψ.hasFDerivAt).congr_of_eventuallyEq hGσ).fderiv
    refine (injective_iff_map_eq_zero _).2 fun w hw ↦ him.injective_fderiv z₀ h0 ?_
    rw [map_zero, h3, ContinuousLinearMap.comp_apply, hw, map_zero]
  have hmap := hψ.map_nhds_eq_of_surj (LinearMap.range_eq_top.2
    (LinearMap.injective_iff_surjective.1 hinj))
  have hN : ψ '' {z | z ∈ V ∧ G z = σ i (ψ z)} ∈ 𝓝 (ψ z₀) := by
    rw [← hmap]
    exact image_mem_map (inter_mem hV hGσ)
  refine ⟨O ∩ π ⁻¹' _, inter_mem (hO.mem_nhds hyO) (π.continuous.continuousAt.preimage_mem_nhds hN),
    ?_⟩
  rintro x ⟨⟨hxO, z, ⟨hz, hzσ⟩, hzx⟩, hxX⟩
  obtain ⟨w, hw, rfl⟩ := hσO.superset ⟨hxX, hxO⟩
  rw [hσ.proj i w hw] at hzx
  exact ⟨z, hz, by rw [hzσ, hzx]⟩

/-- The functions of the Lelong class that are nonpositive on `M` are uniformly bounded near the
good points of `M`. -/
private lemma exists_lelongBelow_le_near (hM : IsCompact M) (hMne : M.Nonempty)
    (hs : IsSmoothSubmanifold n M) (ha : HasAlgebraicDimLE n M) {π : Cn m →L[ℂ] Cn n}
    {D : MvPolynomial (Fin n) ℂ} {d : ℕ}
    (hX : Pluripotential.IsCover (complexification M) π D d) :
    ∀ y ∈ toCn '' M ∩ Pluripotential.goodPart (complexification M) π D, ∃ U ∈ 𝓝 y, ∃ B : ℝ,
      ∀ x ∈ U ∩ complexification M, ∀ u ∈ lelongBelow (univ : Set M) (fun _ ↦ 0), u x ≤ B := by
  rintro _ ⟨⟨a, haM, rfl⟩, hag⟩
  obtain ⟨ρ, hρ, hρ1, hch⟩ := exists_complexChart hM hs ha
  obtain ⟨θ, hθ, -, hBW⟩ := exists_bernsteinWalsh_chart hM hMne hs ha
  obtain ⟨B, hB, hBW⟩ := hBW ρ hρ hρ1
  obtain ⟨P, g, G, h⟩ := hch a haM
  have h0ρ : (0 : Cn n) ∈ openPoly n ρ := fun i ↦ by simpa using hρ
  have hG0 : G 0 = toCn a := by
    have h1 := h.real 0 fun i ↦ by simpa using hρ.le
    rw [h.map_zero] at h1
    rw [← h1]
    congr 1
  have hV : openPoly n (θ * ρ) ∈ 𝓝 (0 : Cn n) :=
    (isOpen_openPoly n _).mem_nhds fun i ↦ by simpa using mul_pos hθ hρ
  obtain ⟨U, hU, hUG⟩ := exists_mem_nhds_subset_image hX (h.isImmersedIn hρ) h0ρ
    (h.analyticOnNhd 0 fun i ↦ by simpa using hρ.le) (hG0.symm ▸ hag) hV
  refine ⟨U, hG0 ▸ hU, 2 * Real.log B, fun x hx u hu ↦ ?_⟩
  obtain ⟨z, hz, rfl⟩ := hUG x hx
  exact IsLelong.le_of_bernsteinWalsh hM hB
    (fun k hk p hp A hA ↦ hBW a P g G h z (fun i ↦ (hz i).le) k hk p hp A hA) hu.1
    fun x hx ↦ hu.2 ⟨x, hx⟩ (mem_univ _)

/-- The functions of the Lelong class that are nonpositive on a compact smooth variety are locally
uniformly bounded on its complexification. -/
theorem exists_forall_lelongBelow_le (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) :
    ∀ z ∈ complexification M, ∃ U ∈ 𝓝 z, ∃ B : ℝ, ∀ w ∈ U ∩ complexification M,
      ∀ u ∈ lelongBelow (univ : Set M) fun _ ↦ 0, u w ≤ B := by
  rcases M.eq_empty_or_nonempty with rfl | hMne
  · intro z hz
    have := hz 1 fun x hx ↦ hx.elim
    simp at this
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  obtain ⟨π, D, d, hX, hS⟩ := exists_isCover_of_isSmoothSubmanifold hM hMne hs ha
  have hnear := exists_lelongBelow_le_near hM hMne hs ha hX
  set K : Set (Cn m) := (fun x : M ↦ toCn (x : Rn m)) '' univ
  have hK : IsCompact K := isCompact_univ.image continuous_toCn_val
  have hb : Pluripotential.IsLocallyBoundedOn (complexification M) K fun _ ↦ 0 := by
    rw [complexification_eq_zariskiHull] at hX hS hnear ⊢
    refine hX.isLocallyBoundedOn hS fun y hy ↦ ?_
    obtain ⟨U, hU, B, hB⟩ := hnear y hy
    exact ⟨U, hU, B, fun x hx v hv ↦ hB x hx v
      (mem_lelongBelow_of_mem_smoothClass (fun _ _ ↦ rfl) hv)⟩
  intro z hz
  obtain ⟨U, hU, B, hB⟩ := hb z hz
  refine ⟨U, hU, B + 1, fun w hw u hu ↦ ?_⟩
  obtain ⟨v, hv⟩ := Pluripotential.smoothClass_nonempty (φ := fun _ ↦ (0 : ℝ)) hK continuous_const
  obtain ⟨u', h1, h2, h3, h4⟩ := exists_smooth_of_mem_lelongBelow isCompact_univ continuous_const
    (Φ := fun _ ↦ (0 : ℝ)) (fun _ _ ↦ rfl) hu one_pos
  obtain ⟨v', hv', hmax⟩ := Pluripotential.exists_max_le_smoothClass hK continuous_const h1 h2 h3 hv
  have h5 := hB w hw v' hv'
  have h6 := (le_max_left _ _).trans (hmax w)
  linarith [h4 w]

/-- **The equilibrium measure of a compact smooth variety exists and is unique.** Let `M` be
compact, not empty, smooth of dimension `n` and contained in an algebraic set of dimension `n`.
There is exactly one equilibrium measure of `M`, with `K = M` and the weight `0`. -/
theorem existsUnique_isEquilibriumMeasure (hM : IsCompact M) (hMne : M.Nonempty)
    (hs : IsSmoothSubmanifold n M) (ha : HasAlgebraicDimLE n M) :
    ∃! ν : Measure M, IsEquilibriumMeasure n M univ (fun _ ↦ 0) ν := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  have hμ : IsVolumeForm n M (vol n M) := isVolumeForm_vol
  have hw := hμ.isWeightedMeasure hM hs
  choose K hK using fun k ↦ exists_isKernel (isL2Space_vol hM hs k)
  have hpK : IsPolyKernel M (vol n M) (fun _ ↦ 0) K := fun k ↦ by
    rw [weightedMeasure_zero]; exact hK k
  obtain ⟨ν, hν⟩ := exists_isEquilibriumMeasure ha hw hpK (hμ.bernsteinMarkov hM hs ha hpK)
    (by rw [hμ.support_eq hM hs]; exact exists_forall_lelongBelow_le hM hs ha)
    (exists_isRegularChart hM hMne hs ha)
  rw [hμ.support_eq hM hs] at hν
  exact ⟨ν, hν, fun ν' hν' ↦ hν'.unique isCompact_univ continuous_const hν⟩

end RealSampling
