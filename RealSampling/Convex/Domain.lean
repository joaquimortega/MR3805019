/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Convex.Ball
public import RealSampling.Hilbert.Sampling

/-!
# Smoothly bounded convex domains

The estimates (1.5) of Theorem 4 and their consequences. See `blueprint/M12_Convex.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {n : ℕ} {Ω : Set (Rn n)}
  {K : ℕ → ↥(univ : Set (Rn n)) → ↥(univ : Set (Rn n)) → ℝ}

/-! ## Lebesgue measure on a domain -/

private lemma integral_domainMeasure (f : Rn n → ℝ) :
    ∫ x, f x ∂domainMeasure Ω = ∫ y in Ω, f y := by
  rw [domainMeasure, integral_subtype_comap MeasurableSet.univ, setIntegral_univ]

private lemma lintegral_domainMeasure (f : Rn n → ℝ≥0∞) :
    ∫⁻ x, f x ∂domainMeasure Ω = ∫⁻ y in Ω, f y := by
  rw [domainMeasure, lintegral_subtype_comap MeasurableSet.univ, setLIntegral_univ]

private lemma domainMeasure_preimage {s : Set (Rn n)} (hs : MeasurableSet s) :
    domainMeasure Ω (Subtype.val ⁻¹' s) = volume (s ∩ Ω) := by
  rw [domainMeasure, comap_subtypeVal_apply MeasurableSet.univ, Subtype.image_preimage_coe,
    univ_inter, Measure.restrict_apply hs]

private lemma weightedMeasure_zero {X : Type*} [MeasurableSpace X] (μ : Measure X) (k : ℕ) :
    weightedMeasure μ (fun _ ↦ 0) k = μ := by
  simp [weightedMeasure]

/-- A second order Taylor bound for a smooth function near the points of a compact set. -/
private lemma exists_taylor_bound {ρ : Rn n → ℝ} (hρ : ContDiff ℝ ∞ ρ) (B : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ b z : Rn n, ‖b‖ ≤ B → ‖z‖ ≤ 1 →
      |ρ (b + z) - ρ b - fderiv ℝ ρ b z| ≤ A * ‖z‖ ^ 2 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ ρ) := hρ.fderiv_right (WithTop.coe_le_coe.2 le_top)
  obtain ⟨A, hA⟩ := h1.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : Rn n) (B + 1)) (isCompact_closedBall _ _)
  refine ⟨max (A : ℝ) 1, le_max_right _ _, fun b z hb hz ↦ ?_⟩
  have hb' : b ∈ closedBall (0 : Rn n) (B + 1) := by
    rw [mem_closedBall_zero_iff]
    linarith
  have hsub : closedBall b ‖z‖ ⊆ closedBall (0 : Rn n) (B + 1) := by
    intro y hy
    rw [mem_closedBall_iff_norm] at hy
    rw [mem_closedBall_zero_iff]
    have := norm_le_norm_add_norm_sub' y b
    linarith
  have hlip : ∀ y ∈ closedBall b ‖z‖, ‖fderiv ℝ ρ y - fderiv ℝ ρ b‖ ≤ max (A : ℝ) 1 * ‖z‖ := by
    intro y hy
    have h2 := hA.norm_sub_le (hsub hy) hb'
    refine h2.trans (mul_le_mul (le_max_left _ _) ?_ (norm_nonneg _)
      (le_trans zero_le_one (le_max_right _ _)))
    rwa [← mem_closedBall_iff_norm]
  have := (convex_closedBall b ‖z‖).norm_image_sub_le_of_norm_fderiv_le'
    (φ := fderiv ℝ ρ b) (f := ρ)
    (fun w _ ↦ (hρ.differentiable (by simp)).differentiableAt) hlip
    (mem_closedBall_self (norm_nonneg z)) (y := b + z) (by simp)
  rw [add_sub_cancel_left, Real.norm_eq_abs] at this
  rwa [pow_two, ← mul_assoc]

private lemma IsSmoothConvexDomain.isOpen' (hΩ : IsSmoothConvexDomain Ω) : IsOpen Ω := by
  obtain ⟨ρ, hρ, hΩρ, -⟩ := hΩ.exists_defining
  exact hΩρ ▸ isOpen_lt hρ.continuous continuous_const

/-- A domain with smooth boundary contains, at each boundary point, a tangent ball of fixed
radius. -/
theorem IsSmoothConvexDomain.exists_interior_ball (hΩ : IsSmoothConvexDomain Ω) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Ω, ∃ a : Rn n, ball a r ⊆ Ω ∧ x ∈ ball a r ∧
      min r (infDist x Ωᶜ) ≤ r - dist x a := by
  obtain ⟨ρ, hρ, hΩρ, hgrad⟩ := hΩ.exists_defining
  have hρc : Continuous ρ := hρ.continuous
  have hΩo : IsOpen Ω := hΩ.isOpen'
  -- the boundary is compact and the gradient does not vanish on it
  set S : Set (Rn n) := closure Ω ∩ {x | ρ x = 0}
  have hSc : IsCompact S :=
    hΩ.isBounded.isCompact_closure.inter_right (isClosed_eq hρc continuous_const)
  have hDc : Continuous (fderiv ℝ ρ) := hρ.continuous_fderiv (by simp)
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ b ∈ S, c ≤ ‖fderiv ℝ ρ b‖ := by
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨b, hb, hmin⟩ := hSc.exists_isMinOn h hDc.norm.continuousOn
    exact ⟨‖fderiv ℝ ρ b‖, norm_pos_iff.2 (hgrad b hb.2), fun x hx ↦ hmin hx⟩
  obtain ⟨B, hB⟩ := hΩ.isBounded.closure.exists_norm_le
  obtain ⟨A, hA1, hA⟩ := exists_taylor_bound hρ B
  have : 0 < A := lt_of_lt_of_le one_pos hA1
  set r : ℝ := min (1 / 2) (c / (4 * A))
  have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
  refine ⟨r, hr0, fun x hx ↦ ?_⟩
  rcases Ωᶜ.eq_empty_or_nonempty with hcompl | hcompl
  · refine ⟨x, ?_, mem_ball_self hr0, ?_⟩
    · rw [compl_empty_iff.1 hcompl]
      exact subset_univ _
    · rw [dist_self, sub_zero]
      exact min_le_left _ _
  set d := infDist x Ωᶜ with hd
  rcases le_or_gt r d with hrd | hrd
  · refine ⟨x, (ball_subset_ball hrd).trans ball_infDist_compl_subset, mem_ball_self hr0, ?_⟩
    rw [dist_self, sub_zero]
    exact min_le_left _ _
  obtain ⟨b, hbc, hbd⟩ := hΩo.isClosed_compl.exists_infDist_eq_dist hcompl x
  rw [← hd] at hbd
  have hd0 : 0 < d := hbd ▸ dist_pos.2 fun h ↦ hbc (h ▸ hx)
  have hbcl : b ∈ closure Ω := by
    refine closure_mono (ball_infDist_compl_subset : ball x d ⊆ Ω) ?_
    rw [closure_ball x hd0.ne', mem_closedBall, dist_comm, ← hbd]
  have hρb : ρ b = 0 := by
    refine le_antisymm ?_ ?_
    · have : closure Ω ⊆ {y | ρ y ≤ 0} :=
        closure_minimal (by rw [hΩρ]; exact fun y hy ↦ (show ρ y < 0 from hy).le)
          (isClosed_le hρc continuous_const)
      exact this hbcl
    · rw [hΩρ] at hbc
      exact not_lt.1 hbc
  have hbS : b ∈ S := ⟨hbcl, hρb⟩
  -- the outer normal at `b`
  set w : Rn n := (InnerProductSpace.toDual ℝ (Rn n)).symm (fderiv ℝ ρ b) with hw
  have hwD : ∀ z, fderiv ℝ ρ b z = inner ℝ w z := fun z ↦ by
    rw [hw, InnerProductSpace.toDual_symm_apply]
  have hwn : ‖w‖ = ‖fderiv ℝ ρ b‖ := LinearIsometryEquiv.norm_map _ _
  have hcw : c ≤ ‖w‖ := hwn ▸ hc b hbS
  have hw0 : 0 < ‖w‖ := lt_of_lt_of_le hc0 hcw
  set ν : Rn n := ‖w‖⁻¹ • w with hν
  have hν1 : ‖ν‖ = 1 := by
    rw [hν, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne']
  have hwν : w = ‖w‖ • ν := by rw [hν, smul_inv_smul₀ hw0.ne']
  have hDν : ∀ z, fderiv ℝ ρ b z = ‖w‖ * inner ℝ ν z := fun z ↦ by
    conv_lhs => rw [hwD, hwν]
    rw [real_inner_smul_left]
  have hbB : ‖b‖ ≤ B := hB b hbcl
  -- the foot of `x` is along the normal
  have hxb : x = b - d • ν := by
    set u : Rn n := d⁻¹ • (b - x) with hu
    have hu1 : ‖u‖ = 1 := by
      rw [hu, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hd0, ← dist_eq_norm,
        dist_comm, ← hbd, inv_mul_cancel₀ hd0.ne']
    have hdu : d • u = b - x := by rw [hu, smul_inv_smul₀ hd0.ne']
    suffices h : ν = u by
      rw [h, hdu, sub_sub_cancel]
    by_contra hne
    have h1 : inner ℝ ν u < (1 : ℝ) := (inner_lt_one_iff_real_of_norm_eq_one hν1 hu1).2 hne
    set v : Rn n := ν - u with hv
    set η : ℝ := 1 - inner ℝ ν u with hη
    have : 0 < η := by linarith
    have hνv : inner ℝ ν v = η := by
      rw [hv, inner_sub_right, real_inner_self_eq_norm_sq, hν1, one_pow]
    have huv : inner ℝ u v = -η := by
      rw [hv, inner_sub_right, real_inner_self_eq_norm_sq, hu1, one_pow, real_inner_comm, hη]
      ring
    have hv0 : 0 < ‖v‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    set t : ℝ := min (min (1 / ‖v‖) (d * η / ‖v‖ ^ 2)) (‖w‖ * η / (2 * A * ‖v‖ ^ 2))
    have ht0 : 0 < t := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
    have ht1 : t * ‖v‖ ≤ 1 := (le_div_iff₀ hv0).1 ((min_le_left _ _).trans (min_le_left _ _))
    have ht2 : t * ‖v‖ ^ 2 ≤ d * η :=
      (le_div_iff₀ (by positivity)).1 ((min_le_left _ _).trans (min_le_right _ _))
    have ht3 : t * (2 * A * ‖v‖ ^ 2) ≤ ‖w‖ * η :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have htv : ‖t • v‖ = t * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    have hmem : b + t • v ∈ ball x d := by
      rw [mem_ball_iff_norm, show b + t • v - x = d • u + t • v by rw [hdu]; abel]
      refine (pow_lt_pow_iff_left₀ (norm_nonneg _) hd0.le two_ne_zero).1 ?_
      rw [norm_add_sq_real, norm_smul, htv, real_inner_smul_left, real_inner_smul_right, huv,
        hu1, Real.norm_eq_abs, abs_of_pos hd0]
      have h2 : t * (t * ‖v‖ ^ 2) ≤ t * (d * η) := mul_le_mul_of_nonneg_left ht2 ht0.le
      have h3 : 0 < t * (d * η) := by positivity
      nlinarith
    have hneg : ρ (b + t • v) < 0 := by
      have := (ball_infDist_compl_subset : ball x d ⊆ Ω) hmem
      rwa [hΩρ] at this
    have h4 := (abs_le.1 (hA b (t • v) hbB (htv ▸ ht1))).1
    rw [hρb, sub_zero, htv, hDν, real_inner_smul_right, hνv] at h4
    have h5 : t * (t * (2 * A * ‖v‖ ^ 2)) ≤ t * (‖w‖ * η) := mul_le_mul_of_nonneg_left ht3 ht0.le
    have h6 : 0 < t * (‖w‖ * η) := by positivity
    nlinarith
  -- the tangent ball of radius `r`
  have hdist : dist x (b - r • ν) = r - d := by
    rw [dist_eq_norm, hxb, show b - d • ν - (b - r • ν) = (r - d) • ν by
      rw [sub_smul]; abel, norm_smul, hν1, mul_one, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hrd)]
  refine ⟨b - r • ν, fun y hy ↦ ?_, ?_, ?_⟩
  · set z := y - b with hz
    have hy' : ‖z + r • ν‖ < r := by
      rw [mem_ball_iff_norm] at hy
      rwa [show z + r • ν = y - (b - r • ν) by rw [hz]; abel]
    have h1 : ‖z‖ ^ 2 + 2 * r * inner ℝ ν z < 0 := by
      have h2 := pow_lt_pow_left₀ hy' (norm_nonneg _) two_ne_zero
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hν1, mul_one, Real.norm_eq_abs,
        abs_of_pos hr0, real_inner_comm] at h2
      linarith
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, norm_zero, inner_zero_right] at h1
      norm_num at h1
    have hz2 : 0 < ‖z‖ ^ 2 := by positivity
    have hz1 : ‖z‖ ≤ 1 := by
      have h2 := norm_le_add_norm_add z (r • ν)
      rw [norm_smul, hν1, mul_one, Real.norm_eq_abs, abs_of_pos hr0] at h2
      have : r ≤ 1 / 2 := min_le_left _ _
      linarith
    have h3 := (abs_le.1 (hA b z hbB hz1)).2
    rw [hρb, sub_zero, hDν, show b + z = y by rw [hz]; abel] at h3
    have h4 : r * (4 * A) ≤ c := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h5 : ‖w‖ * (‖z‖ ^ 2 + 2 * r * inner ℝ ν z) < 0 := mul_neg_of_pos_of_neg hw0 h1
    have h6 : r * (4 * A) * ‖z‖ ^ 2 ≤ ‖w‖ * ‖z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (h4.trans hcw) hz2.le
    have h7 : 0 < r * A * ‖z‖ ^ 2 := by positivity
    have h8 : ρ y < 0 := by
      refine lt_of_mul_lt_mul_left (a := 2 * r) ?_ (by positivity)
      have h9 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * r)
      nlinarith
    rw [hΩρ]
    exact h8
  · rw [mem_ball, hdist]
    linarith
  · rw [hdist]
    exact (min_le_right _ _).trans (by linarith)

theorem IsSmoothConvexDomain.isWeightedMeasure (hΩ : IsSmoothConvexDomain Ω) :
    IsWeightedMeasure univ (domainMeasure Ω) fun _ ↦ 0 := by
  have huniv : (Subtype.val ⁻¹' (univ : Set (Rn n)) : Set (univ : Set (Rn n))) = univ := rfl
  refine ⟨⟨?_⟩, ⟨Subtype.val ⁻¹' closure Ω, ?_, ?_⟩, continuous_const, fun p hp ↦ ?_⟩
  · rw [← huniv, domainMeasure_preimage MeasurableSet.univ, univ_inter]
    exact hΩ.isBounded.measure_lt_top
  · rw [Topology.IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe, univ_inter]
    exact hΩ.isBounded.isCompact_closure
  · rw [← preimage_compl, domainMeasure_preimage isClosed_closure.measurableSet.compl]
    have : (closure Ω)ᶜ ∩ Ω = ∅ :=
      eq_empty_of_forall_notMem fun y hy ↦ hy.1 (subset_closure hy.2)
    rw [this, measure_empty]
  · set f : Rn n → ℝ := fun y ↦ MvPolynomial.eval (fun i ↦ y i) p
    have hfc : Continuous f := (MvPolynomial.continuous_eval p).comp (by fun_prop)
    have h1 : ∀ᵐ y ∂volume.restrict Ω, f y = 0 := by
      rw [ae_iff]
      have hm : MeasurableSet {y | ¬f y = 0} :=
        (isClosed_eq hfc continuous_const).measurableSet.compl
      rw [Measure.restrict_apply hm, ← domainMeasure_preimage hm]
      exact ae_iff.1 hp
    have h2 : EqOn f 0 Ω :=
      Measure.eqOn_open_of_ae_eq h1 hΩ.isOpen' hfc.continuousOn continuousOn_const
    obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
      (hΩ.isOpen'.preimage (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ))) (x₀ : Fin n → ℝ)
      (by simpa using hx₀)
    have hp0 : p = 0 := by
      refine MvPolynomial.funext_set (fun i ↦ ball (x₀ i) ε) (fun i ↦ ?_) fun z hz ↦ ?_
      · rw [Real.ball_eq_Ioo]
        exact Ioo_infinite (by linarith)
      · rw [map_zero]
        exact h2 (hball (by rw [ball_pi _ hε]; exact hz))
    rw [hp0, map_zero]

/-! ## The kernels of a domain -/

private lemma IsSmoothConvexDomain.compl_nonempty (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) :
    Ωᶜ.Nonempty := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [nonempty_compl]
  rintro rfl
  exact NormedSpace.unbounded_univ ℝ (Rn n) hΩ.isBounded

private lemma IsSmoothConvexDomain.infDist_pos (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    {x : Rn n} (hx : x ∈ Ω) : 0 < infDist x Ωᶜ :=
  (hΩ.isOpen'.isClosed_compl.notMem_iff_infDist_pos (hΩ.compl_nonempty hn)).1 (not_not.2 hx)

/-- At the nearest boundary point of `x` the domain has a supporting hyperplane, orthogonal to the
segment from `x`. -/
private lemma IsSmoothConvexDomain.exists_support (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    {x : Rn n} (hx : x ∈ Ω) : ∃ b ν : Rn n, ‖ν‖ = 1 ∧ b ∈ closure Ω ∧
      x = b - infDist x Ωᶜ • ν ∧ ∀ y ∈ Ω, inner ℝ (y - b) ν ≤ (0 : ℝ) := by
  have hd0 := hΩ.infDist_pos hn hx
  obtain ⟨b, hbc, hbd⟩ :=
    hΩ.isOpen'.isClosed_compl.exists_infDist_eq_dist (hΩ.compl_nonempty hn) x
  set d := infDist x Ωᶜ
  have hball : ball x d ⊆ Ω := ball_infDist_compl_subset
  have hbcl : b ∈ closure Ω := by
    refine closure_mono hball ?_
    rw [closure_ball x hd0.ne', mem_closedBall, dist_comm, ← hbd]
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hΩ.convex hΩ.isOpen' hbc
  set w : Rn n := (InnerProductSpace.toDual ℝ (Rn n)).symm f
  have hw : ∀ z, f z = inner ℝ w z := fun z ↦ (InnerProductSpace.toDual_symm_apply ..).symm
  have hw0 : 0 < ‖w‖ := by
    refine norm_pos_iff.2 fun h ↦ ?_
    have := hf x hx
    rw [hw, hw, h, inner_zero_left, inner_zero_left] at this
    exact lt_irrefl _ this
  have hnorm : ‖b - x‖ = d := by rw [← dist_eq_norm, dist_comm, ← hbd]
  have hge : d * ‖w‖ ≤ inner ℝ w (b - x) := by
    refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
    set t := max (a / ‖w‖) 0
    have htd : t < d := max_lt ((div_lt_iff₀ hw0).2 ha) hd0
    have ht0 : 0 ≤ t := le_max_right _ _
    have hy : x + t • ‖w‖⁻¹ • w ∈ Ω := by
      refine hball ?_
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hw0.ne', mul_one, Real.norm_eq_abs, abs_of_nonneg ht0]
      exact htd
    have h1 := hf _ hy
    rw [hw, hw, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, pow_two, inv_mul_cancel_left₀ hw0.ne'] at h1
    have h2 : a ≤ t * ‖w‖ := (div_le_iff₀ hw0).1 (le_max_left _ _)
    rw [inner_sub_right]
    linarith
  have heq : inner ℝ w (b - x) = ‖w‖ * ‖b - x‖ :=
    le_antisymm (real_inner_le_norm _ _) (by rw [hnorm, mul_comm]; exact hge)
  rw [inner_eq_norm_mul_iff_real, hnorm] at heq
  set ν : Rn n := ‖w‖⁻¹ • w with hν
  have hbx : b - x = d • ν := by
    rw [hν, smul_comm, heq, inv_smul_smul₀ hw0.ne']
  refine ⟨b, ν, ?_, hbcl, ?_, fun y hy ↦ ?_⟩
  · rw [hν, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne']
  · rw [← hbx, sub_sub_cancel]
  · rw [hν, real_inner_smul_right, real_inner_comm, inner_sub_right, ← hw, ← hw]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 (hf y hy).le)

private lemma IsSmoothConvexDomain.isKernel
    (hK : IsPolyKernel univ (domainMeasure Ω) (fun _ ↦ 0) K) (k : ℕ) :
    IsKernel (polySpace univ k) (domainMeasure Ω) (K k) := by
  simpa only [weightedMeasure_zero] using hK k

private lemma IsSmoothConvexDomain.isL2Space (hΩ : IsSmoothConvexDomain Ω) (k : ℕ) :
    IsL2Space (polySpace (univ : Set (Rn n)) k) (domainMeasure Ω) := by
  simpa only [weightedMeasure_zero] using hΩ.isWeightedMeasure.isL2Space k 0

/-- The diagonal of the kernel is continuous. -/
private lemma IsSmoothConvexDomain.continuous_diag (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel univ (domainMeasure Ω) (fun _ ↦ 0) K) (k : ℕ) :
    Continuous fun x : Rn n ↦ K k ⟨x, mem_univ x⟩ ⟨x, mem_univ x⟩ := by
  obtain ⟨e, he⟩ := (hΩ.isL2Space k).exists_isONB
  simp only [(IsSmoothConvexDomain.isKernel hK k).eq_sum he]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  have h := (continuous_of_mem_polySpace (he.mem i)).comp
    (continuous_id.subtype_mk fun x : Rn n ↦ mem_univ x)
  exact h.mul h

/-- The kernel of the constants is a positive constant. -/
private lemma IsSmoothConvexDomain.exists_kernel_zero (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel univ (domainMeasure Ω) (fun _ ↦ 0) K) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, K 0 x x = c := by
  have hK0 := IsSmoothConvexDomain.isKernel hK 0
  have hV := hΩ.isL2Space 0
  have hconst : ∀ x y z, K 0 x y = K 0 x z := by
    intro x y z
    obtain ⟨p, hp, h⟩ := mem_polySpace_iff.1 (hK0.mem x)
    rw [Nat.le_zero, MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hp
    rw [← h, polyFun_apply, polyFun_apply, hp, MvPolynomial.eval_C, MvPolynomial.eval_C]
  obtain ⟨x₀, -⟩ := hΩ.nonempty
  set z : (univ : Set (Rn n)) := ⟨x₀, mem_univ _⟩
  refine ⟨K 0 z z, ?_, fun x ↦ ?_⟩
  · exact hK0.diag_pos hV (const_mem_polySpace 1 0) (x := z) one_ne_zero
  · rw [hconst x x z, hK0.symm hV x z, hconst z x z]

private lemma IsSmoothConvexDomain.support_subset (Ω : Set (Rn n)) :
    (domainMeasure Ω).support ⊆ Subtype.val ⁻¹' closure Ω := by
  refine Measure.support_subset_of_isClosed (isClosed_closure.preimage continuous_subtypeVal) ?_
  rw [mem_ae_iff, ← preimage_compl, domainMeasure_preimage isClosed_closure.measurableSet.compl]
  have : (closure Ω)ᶜ ∩ Ω = ∅ := eq_empty_of_forall_notMem fun y hy ↦ hy.1 (subset_closure hy.2)
  rw [this, measure_empty]

/-- **Theorem 4**, the estimates (1.5): `K_k(x, x)` is comparable to `min (kⁿ / √d(x)) k^{n+1}`.
-/
theorem IsSmoothConvexDomain.exists_kernel_bounds (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel univ (domainMeasure Ω) (fun _ ↦ 0) K) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x : (univ : Set (Rn n)), (x : Rn n) ∈ Ω →
      C⁻¹ * min ((k : ℝ) ^ n / √(infDist (x : Rn n) Ωᶜ)) ((k : ℝ) ^ (n + 1)) ≤ K k x x ∧
        K k x x ≤ C * min ((k : ℝ) ^ n / √(infDist (x : Rn n) Ωᶜ)) ((k : ℝ) ^ (n + 1)) := by
  obtain ⟨r, hr0, hr⟩ := hΩ.exists_interior_ball
  obtain ⟨Cb, hCb0, hCb⟩ := exists_sq_eval_le_ball hn
  obtain ⟨B, hB0, hB⟩ := hΩ.isBounded.closure.exists_pos_norm_le
  obtain ⟨Cp, hCp0, hCp⟩ := exists_peak_cube hn (R := 2 * B) (by positivity)
  set c0 : ℝ := min 1 (r / (2 * B)) / r with hc0
  have hc00 : 0 < c0 := div_pos (lt_min one_pos (by positivity)) hr0
  set U : ℝ := Cb * (r ^ n)⁻¹ * (1 + (√c0)⁻¹)
  have hU0 : 0 < U := by positivity
  refine ⟨max U (2 * Cp), lt_max_of_lt_left hU0, fun k hk x hx ↦ ?_⟩
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have hKk := IsSmoothConvexDomain.isKernel hK k
  have hV := hΩ.isL2Space k
  set d := infDist (x : Rn n) Ωᶜ with hd
  have hd0 : 0 < d := hΩ.infDist_pos hn hx
  have hxB : ‖(x : Rn n)‖ ≤ B := hB _ (subset_closure hx)
  set v := K k x x with hv
  have hv0 : 0 ≤ v := hKk.diag_nonneg x
  obtain ⟨b, ν, hν, hbcl, hxb, hsupp⟩ := hΩ.exists_support hn hx
  rw [← hd] at hxb
  have hbB : ‖b‖ ≤ B := hB _ hbcl
  have hdB : d ≤ 2 * B := by
    have h1 : ‖b - (x : Rn n)‖ = d := by
      rw [show b - (x : Rn n) = d • ν by rw [hxb]; abel, norm_smul, hν, mul_one,
        Real.norm_eq_abs, abs_of_pos hd0]
    have := norm_sub_le b (x : Rn n)
    linarith
  set m := min ((k : ℝ) ^ n / √d) ((k : ℝ) ^ (n + 1)) with hm
  have hm0 : 0 < m := lt_min (by positivity) (by positivity)
  constructor
  · -- the lower bound, with a peak polynomial
    obtain ⟨p, hpd, hp1, hpi⟩ := hCp k hk b ν hν d hd0.le hdB Ω
      hΩ.isOpen'.measurableSet fun y hy ↦ by
        refine ⟨?_, hsupp y hy⟩
        rw [dist_eq_norm]
        have := norm_sub_le y b
        have := hB _ (subset_closure hy)
        linarith
    rw [← hxb] at hp1
    have h1 := hKk.sq_le hV (mem_polySpace_iff.2 ⟨p, hpd, rfl⟩) x
    rw [integral_domainMeasure (fun y ↦ MvPolynomial.eval (fun i ↦ y i) p ^ 2) |>.symm
      |> fun h ↦ show ∫ y, polyFun univ p y ^ 2 ∂domainMeasure Ω =
        ∫ y in Ω, MvPolynomial.eval (fun i ↦ y i) p ^ 2 from h.symm, polyFun_apply, hp1,
      one_pow] at h1
    have h2 : m * (√d / (k : ℝ) ^ n + 1 / (k : ℝ) ^ (n + 1)) ≤ 2 := by
      have h3 : m * (√d / (k : ℝ) ^ n) ≤ 1 := by
        refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq ?_
        have : √d ≠ 0 := (Real.sqrt_pos.2 hd0).ne'
        field_simp
      have h4 : m * (1 / (k : ℝ) ^ (n + 1)) ≤ 1 := by
        refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq ?_
        field_simp
      linarith
    have h5 : m ≤ 2 * Cp * v := by
      have h6 := h1.trans (mul_le_mul_of_nonneg_left hpi hv0)
      have h7 := mul_le_mul_of_nonneg_left h6 hm0.le
      have h8 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hv0 hCp0.le)
      nlinarith
    rw [inv_mul_le_iff₀ (lt_max_of_lt_left hU0)]
    exact h5.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hv0)
  · -- the upper bound, with a ball inside the domain
    obtain ⟨a, hball, hxa, hmin⟩ := hr x hx
    obtain ⟨p, hpd, hp⟩ := mem_polySpace_iff.1 (hKk.mem x)
    have hpx : MvPolynomial.eval (fun i ↦ (x : Rn n) i) p = v := by
      rw [hv, ← hp, polyFun_apply]
    have hint : ∫ y in ball a r, MvPolynomial.eval (fun i ↦ y i) p ^ 2 ≤ v := by
      have h1 : v = ∫ y in Ω, MvPolynomial.eval (fun i ↦ y i) p ^ 2 := by
        rw [hv, hKk.diag_eq x, ← integral_domainMeasure, ← hp]
        rfl
      rw [h1]
      refine setIntegral_mono_set ?_ (ae_of_all _ fun _ ↦ sq_nonneg _)
        (Eventually.of_forall hball)
      exact ((((MvPolynomial.continuous_eval p).comp
        (PiLp.continuous_ofLp 2 _)).pow 2).continuousOn.integrableOn_compact
          hΩ.isBounded.isCompact_closure).mono_set subset_closure
    obtain ⟨h1, h2⟩ := hCb k hk p hpd a r hr0 x hxa
    rw [hpx] at h1 h2
    set s := (r - dist (x : Rn n) a) / r with hs
    have hsd : c0 * d ≤ s := by
      rw [hs, hc0, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right (le_trans ?_ hmin) hr0.le
      rcases le_total d r with h | h
      · rw [← hd, min_eq_right h]
        exact mul_le_of_le_one_left hd0.le (min_le_left _ _)
      · rw [← hd, min_eq_left h]
        refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hd0.le).trans ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hdB hr0.le
    rcases hv0.eq_or_lt with hv' | hv'
    · rw [← hv']
      exact mul_nonneg (le_trans hU0.le (le_max_left _ _)) hm0.le
    have h3 : √s * v ≤ Cb * (k : ℝ) ^ n * (r ^ n)⁻¹ := by
      refine le_of_mul_le_mul_right ?_ hv'
      calc √s * v * v = √s * v ^ 2 := by ring
        _ ≤ _ := h1.trans (mul_le_mul_of_nonneg_left hint (by positivity))
    have h4 : v ≤ Cb * (k : ℝ) ^ (n + 1) * (r ^ n)⁻¹ := by
      refine le_of_mul_le_mul_right ?_ hv'
      calc v * v = v ^ 2 := by ring
        _ ≤ _ := h2.trans (mul_le_mul_of_nonneg_left hint (by positivity))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left U (2 * Cp)) hm0.le)
    rw [hm, mul_min_of_nonneg _ _ hU0.le]
    have hc : 0 ≤ (√c0)⁻¹ := by positivity
    refine le_min ?_ ?_
    · have h5 : √c0 * √d * v ≤ Cb * (k : ℝ) ^ n * (r ^ n)⁻¹ := by
        rw [← Real.sqrt_mul hc00.le]
        exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsd) hv0).trans h3
      have h6 : v ≤ Cb * (r ^ n)⁻¹ * (√c0)⁻¹ * ((k : ℝ) ^ n / √d) := by
        have h7 : 0 < √c0 * √d := mul_pos (Real.sqrt_pos.2 hc00) (Real.sqrt_pos.2 hd0)
        rw [← le_div_iff₀' h7] at h5
        refine h5.trans_eq ?_
        field_simp
      refine h6.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
    · refine h4.trans ?_
      have h5 : Cb * (r ^ n)⁻¹ ≤ U :=
        le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hc)
      refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h5 (by positivity))

theorem IsSmoothConvexDomain.bernsteinMarkov (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel univ (domainMeasure Ω) (fun _ ↦ 0) K) :
    BernsteinMarkov (domainMeasure Ω) (fun _ ↦ 0) K := by
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := hΩ.exists_kernel_bounds hn hK
  obtain ⟨c, -, hc⟩ := hΩ.exists_kernel_zero hK
  set B := max C c
  have hB0 : 0 ≤ B := le_trans hC0.le (le_max_left _ _)
  set m : ℝ := min 1 (ε / (n + 1))
  have hm0 : 0 < m := lt_min one_pos (by positivity)
  refine ⟨B / m ^ (n + 1), fun k x hx ↦ ?_⟩
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one]
  have hΩk : ∀ y ∈ Ω, K k ⟨y, mem_univ y⟩ ⟨y, mem_univ y⟩ ≤ B * ((k : ℝ) + 1) ^ (n + 1) := by
    intro y hy
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [hc, Nat.cast_zero, zero_add, one_pow, mul_one]
      exact le_max_right _ _
    refine (hC k hk ⟨y, mem_univ y⟩ hy).2.trans ?_
    refine mul_le_mul (le_max_left _ _) ((min_le_right _ _).trans ?_)
      (le_min (by positivity) (by positivity)) hB0
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
  have hcl : K k x x ≤ B * ((k : ℝ) + 1) ^ (n + 1) :=
    closure_minimal (t := {y : Rn n | K k ⟨y, mem_univ y⟩ ⟨y, mem_univ y⟩ ≤
      B * ((k : ℝ) + 1) ^ (n + 1)}) hΩk
      (isClosed_le (hΩ.continuous_diag hK k) continuous_const)
      (IsSmoothConvexDomain.support_subset Ω hx)
  refine hcl.trans ?_
  have h1 : (m * ((k : ℝ) + 1)) ^ (n + 1) ≤ Real.exp (ε * k) := by
    have h2 : m * ((k : ℝ) + 1) ≤ Real.exp (ε * k / (n + 1)) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      have h3 : m * (k : ℝ) ≤ ε / (n + 1) * k :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
      have h4 : m ≤ 1 := min_le_left _ _
      rw [mul_add, mul_one, mul_div_right_comm]
      linarith
    refine (pow_le_pow_left₀ (by positivity) h2 _).trans_eq ?_
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    field_simp
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hm0 _), mul_assoc, ← mul_pow, mul_comm _ m]
  exact mul_le_mul_of_nonneg_left h1 hB0

theorem IsSmoothConvexDomain.moderateGrowth (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel univ (domainMeasure Ω) (fun _ ↦ 0) K) :
    ModerateGrowth (domainMeasure Ω) K := by
  obtain ⟨C, hC0, hC⟩ := hΩ.exists_kernel_bounds hn hK
  obtain ⟨c, hc0, hc⟩ := hΩ.exists_kernel_zero hK
  set D := max (C * C * 2 ^ (n + 1)) (C / c)
  refine ⟨D, fun k x hx ↦ ?_⟩
  have hΩk : ∀ y ∈ Ω, K (k + 1) ⟨y, mem_univ y⟩ ⟨y, mem_univ y⟩ ≤
      D * K k ⟨y, mem_univ y⟩ ⟨y, mem_univ y⟩ := by
    intro y hy
    set z : (univ : Set (Rn n)) := ⟨y, mem_univ y⟩
    have h1 := (hC (k + 1) (by omega) z hy).2
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h2 : K (0 + 1) z z ≤ C := by
        refine h1.trans (mul_le_of_le_one_right hC0.le ((min_le_right _ _).trans_eq ?_))
        simp
      refine h2.trans ?_
      rw [hc]
      calc C = C / c * c := (div_mul_cancel₀ C hc0.ne').symm
        _ ≤ D * c := mul_le_mul_of_nonneg_right (le_max_right _ _) hc0.le
    have h2 := (hC k hk z hy).1
    have hKk : 0 ≤ K k z z := (IsSmoothConvexDomain.isKernel hK k).diag_nonneg z
    set d := infDist (z : Rn n) Ωᶜ
    have hk1 : (((k + 1 : ℕ) : ℝ)) ≤ 2 * k := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      push_cast
      linarith
    have h3 : min (((k + 1 : ℕ) : ℝ) ^ n / √d) (((k + 1 : ℕ) : ℝ) ^ (n + 1)) ≤
        2 ^ (n + 1) * min ((k : ℝ) ^ n / √d) ((k : ℝ) ^ (n + 1)) := by
      rw [mul_min_of_nonneg _ _ (by positivity)]
      refine min_le_min ?_ ?_
      · rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hk1 n).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_succ n))
          (by positivity)
      · rw [← mul_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hk1 _
    rw [inv_mul_le_iff₀ hC0] at h2
    calc K (k + 1) z z ≤ C * (2 ^ (n + 1) * (C * K k z z)) :=
          h1.trans (mul_le_mul_of_nonneg_left
            (h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) hC0.le)
      _ = C * C * 2 ^ (n + 1) * K k z z := by ring
      _ ≤ D * K k z z := mul_le_mul_of_nonneg_right (le_max_left _ _) hKk
  exact closure_minimal (t := {y : Rn n | K (k + 1) ⟨y, mem_univ y⟩ ⟨y, mem_univ y⟩ ≤
      D * K k ⟨y, mem_univ y⟩ ⟨y, mem_univ y⟩}) hΩk
    (isClosed_le (hΩ.continuous_diag hK (k + 1))
      (continuous_const.mul (hΩ.continuous_diag hK k)))
    (IsSmoothConvexDomain.support_subset Ω hx)

/-- The dimension of the space of the polynomials of degree at most `k` on `ℝⁿ`. -/
private lemma dimPoly_univ_bounds (k : ℕ) :
    (k / n + 1) ^ n ≤ dimPoly (univ : Set (Rn n)) k ∧
      dimPoly (univ : Set (Rn n)) k ≤ (k + 1) ^ n := by
  have hinj : Function.Injective (polyFun (univ : Set (Rn n))) := by
    intro p q h
    refine MvPolynomial.funext fun y ↦ ?_
    simpa [polyFun_apply] using congrFun h ⟨WithLp.toLp 2 y, mem_univ _⟩
  have hdim : dimPoly (univ : Set (Rn n)) k =
      Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin n) ℝ k) :=
    (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm
  have : Module.Finite ℝ (MvPolynomial.restrictTotalDegree (Fin n) ℝ k) :=
    Module.Finite.equiv (Submodule.equivMapOfInjective _ hinj _).symm
  rw [hdim]
  -- the monomials with all exponents at most `j`
  have hli : ∀ j : ℕ, LinearIndependent ℝ fun a : Fin n → Fin (j + 1) ↦
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (a i : ℕ)) (1 : ℝ) := by
    intro j
    have h := (MvPolynomial.basisMonomials (Fin n) ℝ).linearIndependent.comp
      (fun a : Fin n → Fin (j + 1) ↦ Finsupp.equivFunOnFinite.symm fun i ↦ (a i : ℕ))
      (fun a b h ↦ funext fun i ↦ Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i))
    simpa only [MvPolynomial.coe_basisMonomials, Function.comp_def] using h
  have hcard : ∀ j : ℕ, Fintype.card (Fin n → Fin (j + 1)) = (j + 1) ^ n := fun j ↦ by simp
  constructor
  · have hmem : ∀ a : Fin n → Fin (k / n + 1),
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (a i : ℕ)) (1 : ℝ) ∈
          MvPolynomial.restrictTotalDegree (Fin n) ℝ k := by
      intro a
      rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_monomial _ one_ne_zero,
        Finsupp.sum_fintype _ _ fun _ ↦ rfl]
      refine (Finset.sum_le_sum (g := fun _ ↦ k / n) fun i _ ↦ ?_).trans ?_
      · simpa using Nat.lt_succ_iff.1 (a i).isLt
      · simpa using Nat.mul_div_le k n
    have h : LinearIndependent ℝ fun a : Fin n → Fin (k / n + 1) ↦
        (⟨_, hmem a⟩ : MvPolynomial.restrictTotalDegree (Fin n) ℝ k) :=
      LinearIndependent.of_comp (Submodule.subtype _) (hli _)
    rw [← hcard]
    exact h.fintype_card_le_finrank
  · have hle : MvPolynomial.restrictTotalDegree (Fin n) ℝ k ≤ Submodule.span ℝ (range
        fun a : Fin n → Fin (k + 1) ↦
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (a i : ℕ)) (1 : ℝ)) := by
      intro p hp
      rw [MvPolynomial.mem_restrictTotalDegree] at hp
      rw [p.as_sum]
      refine Submodule.sum_mem _ fun β hβ ↦ ?_
      have hβk : ∀ i, β i < k + 1 := fun i ↦
        Nat.lt_succ_of_le
          ((Finsupp.le_degree i β).trans ((MvPolynomial.le_totalDegree hβ).trans hp))
      have : MvPolynomial.monomial β (p.coeff β) = p.coeff β •
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ β i) (1 : ℝ) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        congr 2
        exact Finsupp.ext fun _ ↦ rfl
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun i ↦ ⟨β i, hβk i⟩, rfl⟩)
    have : FiniteDimensional ℝ (Submodule.span ℝ (range fun a : Fin n → Fin (k + 1) ↦
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (a i : ℕ)) (1 : ℝ))) :=
      FiniteDimensional.span_of_finite ℝ (finite_range _)
    refine (Submodule.finrank_mono hle).trans ((finrank_range_le_card _).trans ?_)
    rw [hcard]

/-- Finite measures that compare on the nonnegative continuous functions with compact support
compare on all sets. -/
private lemma measure_le_of_lintegral_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (D : ℝ≥0)
    (h : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ D * ∫⁻ x, ENNReal.ofReal (f x) ∂ν) :
    μ ≤ D • ν := by
  have hopen : ∀ U : Set X, IsOpen U → μ U ≤ D * ν U := by
    intro U hU
    rw [hU.measure_eq_iSup_isCompact]
    refine iSup₂_le fun C hCU ↦ iSup_le fun hC ↦ ?_
    obtain ⟨f, h1, h0, hfc, hf01⟩ := exists_continuous_one_zero_of_isCompact hC
      hU.isClosed_compl (disjoint_compl_right_iff_subset.2 hCU)
    have hμ : μ C ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
      rw [← lintegral_indicator_one hC.measurableSet]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x ∈ C
      · rw [indicator_of_mem hx, h1 hx]
        simp
      · rw [indicator_of_notMem hx]
        exact zero_le
    have hν : ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≤ ν U := by
      rw [← lintegral_indicator_one hU.measurableSet]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
        exact ENNReal.ofReal_le_one.2 (hf01 x).2
      · rw [h0 hx]
        simp
    exact hμ.trans ((h f f.continuous hfc fun x ↦ (hf01 x).1).trans (by gcongr))
  refine Measure.le_iff.2 fun A _ ↦ ?_
  have : IsFiniteMeasure (D • ν) := inferInstance
  rw [A.measure_eq_iInf_isOpen (D • ν)]
  refine le_iInf₂ fun U hAU ↦ le_iInf fun hU ↦ (measure_mono hAU).trans ?_
  exact hopen U hU

/-- The measure `d(x)^{-1/2} dx` on `Ω`, where `d(x)` is the distance to the boundary. -/
def boundaryMeasure (Ω : Set (Rn n)) : Measure (univ : Set (Rn n)) :=
  (domainMeasure Ω).withDensity fun x ↦ ENNReal.ofReal (√(infDist (x : Rn n) Ωᶜ))⁻¹

/-- A weak limit of the Bergman measures is comparable to `d(x)^{-1/2} dx`, as the paper says
before Theorem 4. -/
theorem IsSmoothConvexDomain.exists_limit_bounds (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel univ (domainMeasure Ω) (fun _ ↦ 0) K)
    {μeq : Measure (univ : Set (Rn n))} [IsProbabilityMeasure μeq]
    (hlim : BergmanConvergence univ (domainMeasure Ω) (fun _ ↦ 0) K μeq) :
    ∃ D : ℝ≥0, 0 < D ∧ μeq ≤ D • boundaryMeasure Ω ∧ boundaryMeasure Ω ≤ D • μeq := by
  obtain ⟨C, hC0, hC⟩ := hΩ.exists_kernel_bounds hn hK
  have : LocallyCompactSpace (univ : Set (Rn n)) := isOpen_univ.locallyCompactSpace
  have : IsFiniteMeasure (domainMeasure Ω) := hΩ.isWeightedMeasure.isFiniteMeasure
  set w : Rn n → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (√(infDist y Ωᶜ))⁻¹ with hw
  have hwm : Measurable w :=
    ENNReal.measurable_ofReal.comp (continuous_infDist_pt _).measurable.sqrt.inv
  have hdens : Measurable fun x : ↥(univ : Set (Rn n)) ↦ w x := hwm.comp measurable_subtypeVal
  set c1 : ℝ := (n : ℝ) ^ n * C with hc1
  set c2 : ℝ := (C * 2 ^ n)⁻¹ with hc2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc10 : 0 < c1 := by positivity
  have hc20 : 0 < c2 := by positivity
  -- the two inequalities for the test functions
  have key : ∀ f : ↥(univ : Set (Rn n)) → ℝ, Continuous f → HasCompactSupport f →
      (∀ x, 0 ≤ f x) →
      ∫⁻ x, ENNReal.ofReal (f x) ∂μeq ≤
          ENNReal.ofReal c1 * ∫⁻ x, ENNReal.ofReal (f x) ∂boundaryMeasure Ω ∧
        ∫⁻ x, ENNReal.ofReal (f x) ∂boundaryMeasure Ω ≤
          ENNReal.ofReal c2⁻¹ * ∫⁻ x, ENNReal.ofReal (f x) ∂μeq := by
    intro f hf hfs hf0
    set F : Rn n → ℝ := fun y ↦ f ⟨y, mem_univ y⟩
    have hFc : Continuous F := hf.comp (continuous_id.subtype_mk fun x : Rn n ↦ mem_univ x)
    have hbdry : ∫⁻ x, ENNReal.ofReal (f x) ∂boundaryMeasure Ω =
        ∫⁻ y in Ω, w y * ENNReal.ofReal (F y) := by
      have hfm : Measurable fun x ↦ ENNReal.ofReal (f x) :=
        ENNReal.measurable_ofReal.comp hf.measurable
      refine (lintegral_withDensity_eq_lintegral_mul (domainMeasure Ω) hdens hfm).trans ?_
      rw [← lintegral_domainMeasure fun y ↦ w y * ENNReal.ofReal (F y)]
      rfl
    have heq : ENNReal.ofReal (∫ x, f x ∂μeq) = ∫⁻ x, ENNReal.ofReal (f x) ∂μeq :=
      ofReal_integral_eq_lintegral_ofReal (hf.integrable_of_hasCompactSupport hfs)
        (ae_of_all _ hf0)
    have htend := ENNReal.tendsto_ofReal (hlim f hf hfs)
    rw [heq] at htend
    set a : ℕ → ℝ := fun k ↦ (dimPoly (univ : Set (Rn n)) k : ℝ)⁻¹ *
      ∫ x, f x * K k x x ∂weightedMeasure (domainMeasure Ω) (fun _ ↦ 0) k with ha
    set g : ℕ → Rn n → ℝ := fun k y ↦ K k ⟨y, mem_univ y⟩ ⟨y, mem_univ y⟩
    have haeq : ∀ k, ENNReal.ofReal (a k) =
        ENNReal.ofReal (dimPoly (univ : Set (Rn n)) k : ℝ)⁻¹ *
          ∫⁻ y in Ω, ENNReal.ofReal (F y * g k y) := by
      intro k
      have h1 : ∫ x, f x * K k x x ∂weightedMeasure (domainMeasure Ω) (fun _ ↦ 0) k =
          ∫ y in Ω, F y * g k y := by
        rw [weightedMeasure_zero, ← integral_domainMeasure]
      have h2 : IntegrableOn (fun y ↦ F y * g k y) Ω :=
        ((hFc.mul (hΩ.continuous_diag hK k)).continuousOn.integrableOn_compact
          hΩ.isBounded.isCompact_closure).mono_set subset_closure
      simp only [ha, h1]
      rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal h2
        (ae_of_all _ fun y ↦ mul_nonneg (hf0 _)
          ((IsSmoothConvexDomain.isKernel hK k).diag_nonneg _))]
    have hN : ∀ k : ℕ, 1 ≤ k → ((k : ℝ) / n) ^ n ≤ dimPoly (univ : Set (Rn n)) k ∧
        (dimPoly (univ : Set (Rn n)) k : ℝ) ≤ 2 ^ n * (k : ℝ) ^ n := by
      intro k hk
      obtain ⟨h1, h2⟩ := dimPoly_univ_bounds (n := n) k
      constructor
      · have h3 : (k : ℝ) / n ≤ ((k / n + 1 : ℕ) : ℝ) := by
          rw [div_le_iff₀ hn0]
          have h4 : k ≤ (k / n + 1) * n := (Nat.lt_div_mul_add hn).le.trans_eq (by ring)
          exact_mod_cast h4
        refine (pow_le_pow_left₀ (by positivity) h3 n).trans ?_
        exact_mod_cast h1
      · rw [← mul_pow]
        have h3 : (dimPoly (univ : Set (Rn n)) k : ℝ) ≤ ((k : ℝ) + 1) ^ n := by
          exact_mod_cast h2
        have h4 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        exact h3.trans (pow_le_pow_left₀ (by positivity) (by linarith) n)
    have hgm : Measurable fun y ↦ w y * ENNReal.ofReal (F y) :=
      hwm.mul (ENNReal.measurable_ofReal.comp hFc.measurable)
    constructor
    · refine le_of_tendsto htend (eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩)
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      have hNk : (0 : ℝ) < dimPoly (univ : Set (Rn n)) k :=
        lt_of_lt_of_le (pow_pos (div_pos hk0 hn0) n) (hN k hk).1
      have h1 : ∫⁻ y in Ω, ENNReal.ofReal (F y * g k y) ≤
          ENNReal.ofReal (C * (k : ℝ) ^ n) * ∫⁻ y in Ω, w y * ENNReal.ofReal (F y) := by
        rw [← lintegral_const_mul _ hgm]
        refine setLIntegral_mono' hΩ.isOpen'.measurableSet fun y hy ↦ ?_
        have h2 : g k y ≤ C * (k : ℝ) ^ n * (√(infDist y Ωᶜ))⁻¹ := by
          refine (hC k hk ⟨y, mem_univ y⟩ hy).2.trans ?_
          rw [mul_assoc, ← div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (min_le_left _ _) hC0.le
        simp only [hw]
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_comm (F y)]
        exact mul_le_mul_of_nonneg_right h2 (hf0 _)
      rw [haeq, hbdry]
      refine (mul_le_mul_right h1 _).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      rw [inv_mul_le_iff₀ hNk, hc1]
      have h3 := mul_le_mul_of_nonneg_right (hN k hk).1
        (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ n * C)
      refine le_trans (le_of_eq ?_) h3
      rw [div_pow]
      field_simp
    · set v : ℕ → Rn n → ℝ≥0∞ := fun j y ↦
        min (w y) j * ENNReal.ofReal (F y) with hv
      have hvm : ∀ j, Measurable (v j) := fun j ↦
        (hwm.min measurable_const).mul (ENNReal.measurable_ofReal.comp hFc.measurable)
      have hmono : Monotone v := fun i j hij y ↦
        mul_le_mul_left (min_le_min le_rfl (by exact_mod_cast hij)) _
      have hsup : ∫⁻ y in Ω, w y * ENNReal.ofReal (F y) = ⨆ j, ∫⁻ y in Ω, v j y := by
        rw [← lintegral_iSup hvm hmono]
        refine lintegral_congr fun y ↦ ?_
        simp only [hv]
        rw [← ENNReal.iSup_mul]
        congr 1
        refine le_antisymm ?_ (iSup_le fun j ↦ min_le_left _ _)
        obtain ⟨j, hj⟩ := ENNReal.exists_nat_gt (show w y ≠ (⊤ : ℝ≥0∞) from ENNReal.ofReal_ne_top)
        exact le_iSup_of_le j (le_min le_rfl hj.le)
      have hj : ∀ j : ℕ, ENNReal.ofReal c2 * ∫⁻ y in Ω, v j y ≤
          ∫⁻ x, ENNReal.ofReal (f x) ∂μeq := by
        intro j
        refine ge_of_tendsto htend (eventually_atTop.2 ⟨max j 1, fun k hk ↦ ?_⟩)
        have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
        have hjk : j ≤ k := le_trans (le_max_left _ _) hk
        have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
        have hNk : (0 : ℝ) < dimPoly (univ : Set (Rn n)) k :=
          lt_of_lt_of_le (pow_pos (div_pos hk0 hn0) n) (hN k hk1).1
        have h1 : ENNReal.ofReal (C⁻¹ * (k : ℝ) ^ n) * ∫⁻ y in Ω, v j y ≤
            ∫⁻ y in Ω, ENNReal.ofReal (F y * g k y) := by
          rw [← lintegral_const_mul _ (hvm j)]
          refine setLIntegral_mono' hΩ.isOpen'.measurableSet fun y hy ↦ ?_
          have h2 : C⁻¹ * (k : ℝ) ^ n * min (√(infDist y Ωᶜ))⁻¹ k ≤ g k y := by
            refine le_trans (le_of_eq ?_) (hC k hk1 ⟨y, mem_univ y⟩ hy).1
            rw [mul_assoc, mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ n),
              ← div_eq_mul_inv, ← pow_succ]
          have h3 : min (w y) j ≤ ENNReal.ofReal (min (√(infDist y Ωᶜ))⁻¹ k) := by
            rw [ENNReal.ofReal_min, ENNReal.ofReal_natCast]
            exact min_le_min le_rfl (by exact_mod_cast hjk)
          simp only [hv]
          refine (mul_le_mul_right (mul_le_mul_left h3 _) _).trans ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_comm (F y)]
          exact mul_le_mul_of_nonneg_right h2 (hf0 _)
        rw [haeq]
        refine le_trans ?_ (mul_le_mul_right h1 _)
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        rw [le_inv_mul_iff₀ hNk, hc2]
        refine (mul_le_mul_of_nonneg_right (hN k hk1).2 (by positivity)).trans_eq ?_
        field_simp
      have h1 : ENNReal.ofReal c2 * ∫⁻ x, ENNReal.ofReal (f x) ∂boundaryMeasure Ω ≤
          ∫⁻ x, ENNReal.ofReal (f x) ∂μeq := by
        rw [hbdry, hsup, ENNReal.mul_iSup]
        exact iSup_le hj
      have h0 : ENNReal.ofReal c2 ≠ 0 := (ENNReal.ofReal_pos.2 hc20).ne'
      rw [ENNReal.ofReal_inv_of_pos hc20]
      refine le_trans (le_of_eq ?_) (mul_le_mul_right h1 _)
      rw [← mul_assoc, ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_mul]
  -- the measure `boundaryMeasure Ω` is finite
  have hfin : IsFiniteMeasure (boundaryMeasure Ω) := by
    set S : Set ↥(univ : Set (Rn n)) := Subtype.val ⁻¹' closure Ω
    have hSc : IsCompact S := by
      rw [Topology.IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe, univ_inter]
      exact hΩ.isBounded.isCompact_closure
    obtain ⟨f, h1, -, hfc, hf01⟩ := exists_continuous_one_zero_of_isCompact hSc isClosed_empty
      (disjoint_empty _)
    have h2 := (key f f.continuous hfc fun x ↦ (hf01 x).1).2
    have h3 : boundaryMeasure Ω univ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂boundaryMeasure Ω := by
      rw [← lintegral_one]
      refine lintegral_mono_ae ?_
      have h4 : ∀ᵐ x ∂domainMeasure Ω, x ∈ S := by
        rw [ae_iff]
        change domainMeasure Ω (Subtype.val ⁻¹' closure Ω)ᶜ = 0
        rw [← preimage_compl, domainMeasure_preimage isClosed_closure.measurableSet.compl]
        have : (closure Ω)ᶜ ∩ Ω = ∅ :=
          eq_empty_of_forall_notMem fun y hy ↦ hy.1 (subset_closure hy.2)
        rw [this, measure_empty]
      refine (withDensity_absolutelyContinuous _ _).ae_le (h4.mono fun x hx ↦ ?_)
      rw [h1 hx, Pi.one_apply, ENNReal.ofReal_one]
    have h5 : ∫⁻ x, ENNReal.ofReal (f x) ∂μeq ≤ 1 := by
      refine (lintegral_mono fun x ↦ ENNReal.ofReal_le_one.2 (hf01 x).2).trans ?_
      rw [lintegral_one, measure_univ]
    exact ⟨(h3.trans (h2.trans (mul_le_mul_right h5 _))).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.one_lt_top)⟩
  set D : ℝ≥0 := (max c1 c2⁻¹).toNNReal
  have hD0 : 0 < D := Real.toNNReal_pos.2 (lt_max_of_lt_left hc10)
  refine ⟨D, hD0, measure_le_of_lintegral_le D fun f hf hfs hf0 ↦ ?_,
    measure_le_of_lintegral_le D fun f hf hfs hf0 ↦ ?_⟩
  · exact (key f hf hfs hf0).1.trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
  · exact (key f hf hfs hf0).2.trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)

end RealSampling
