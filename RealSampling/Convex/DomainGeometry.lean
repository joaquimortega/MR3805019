/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Defs

/-!
# Geometry of a smoothly bounded convex domain

Facts on a smoothly bounded convex domain `Ω` used for Theorem 4 of Berman and Ortega-Cerdà:
Lebesgue measure on `Ω` is a weighted measure, `Ω` contains at each point a tangent ball of fixed
radius (`IsSmoothConvexDomain.exists_interior_ball`), obtained from a Taylor estimate for a defining
function, and it lies on one side of a supporting hyperplane at the nearest boundary point
(`IsSmoothConvexDomain.exists_support`). See `blueprint/M12_Convex.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {n : ℕ} {Ω : Set (Rn n)}
  {K : ℕ → ↥(univ : Set (Rn n)) → ↥(univ : Set (Rn n)) → ℝ}

/-! ## Lebesgue measure on a domain -/

/-- An integral against `domainMeasure Ω` is an integral over `Ω`. -/
theorem integral_domainMeasure (f : Rn n → ℝ) :
    ∫ x, f x ∂domainMeasure Ω = ∫ y in Ω, f y := by
  rw [domainMeasure, integral_subtype_comap MeasurableSet.univ, setIntegral_univ]

/-- A Lebesgue integral against `domainMeasure Ω` is a Lebesgue integral over `Ω`. -/
theorem lintegral_domainMeasure (f : Rn n → ℝ≥0∞) :
    ∫⁻ x, f x ∂domainMeasure Ω = ∫⁻ y in Ω, f y := by
  rw [domainMeasure, lintegral_subtype_comap MeasurableSet.univ, setLIntegral_univ]

/-- The measure `domainMeasure Ω` of the trace of a measurable set. -/
theorem domainMeasure_preimage {s : Set (Rn n)} (hs : MeasurableSet s) :
    domainMeasure Ω (Subtype.val ⁻¹' s) = volume (s ∩ Ω) := by
  rw [domainMeasure, comap_subtypeVal_apply MeasurableSet.univ, Subtype.image_preimage_coe,
    univ_inter, Measure.restrict_apply hs]

/-- `domainMeasure Ω` does not charge the complement of the closure of `Ω`. -/
theorem domainMeasure_compl_closure (Ω : Set (Rn n)) :
    domainMeasure Ω (Subtype.val ⁻¹' closure Ω)ᶜ = 0 := by
  rw [← preimage_compl, domainMeasure_preimage isClosed_closure.measurableSet.compl]
  have : (closure Ω)ᶜ ∩ Ω = ∅ := eq_empty_of_forall_notMem fun y hy ↦ hy.1 (subset_closure hy.2)
  rw [this, measure_empty]

/-- The support of `domainMeasure Ω` is in the closure of `Ω`. -/
theorem support_domainMeasure_subset (Ω : Set (Rn n)) :
    (domainMeasure Ω).support ⊆ Subtype.val ⁻¹' closure Ω :=
  Measure.support_subset_of_isClosed (isClosed_closure.preimage continuous_subtypeVal)
    (mem_ae_iff.2 (domainMeasure_compl_closure Ω))

/-! ## Elementary properties of the domain -/

/-- A smoothly bounded convex domain is open. -/
protected theorem IsSmoothConvexDomain.isOpen (hΩ : IsSmoothConvexDomain Ω) : IsOpen Ω := by
  obtain ⟨ρ, hρ, hΩρ, -⟩ := hΩ.exists_defining
  exact hΩρ ▸ isOpen_lt hρ.continuous continuous_const

/-- The trace of the closure of the domain is compact. -/
theorem IsSmoothConvexDomain.isCompact_preimage_closure (hΩ : IsSmoothConvexDomain Ω) :
    IsCompact (Subtype.val ⁻¹' closure Ω : Set (univ : Set (Rn n))) := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe, univ_inter]
  exact hΩ.isBounded.isCompact_closure

/-- A continuous function is integrable on the domain. -/
theorem IsSmoothConvexDomain.integrableOn (hΩ : IsSmoothConvexDomain Ω) {f : Rn n → ℝ}
    (hf : Continuous f) : IntegrableOn f Ω :=
  (hf.continuousOn.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set subset_closure

/-- The complement of the domain is not empty. -/
theorem IsSmoothConvexDomain.compl_nonempty (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) :
    Ωᶜ.Nonempty := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [nonempty_compl]
  rintro rfl
  exact NormedSpace.unbounded_univ ℝ (Rn n) hΩ.isBounded

/-- The distance from a point of the domain to the complement is positive. -/
theorem IsSmoothConvexDomain.infDist_pos (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    {x : Rn n} (hx : x ∈ Ω) : 0 < infDist x Ωᶜ :=
  (hΩ.isOpen.isClosed_compl.notMem_iff_infDist_pos (hΩ.compl_nonempty hn)).1 (not_not.2 hx)

/-- A point of an open set has a nearest point in the complement, which is in the closure of the
set. -/
private lemma exists_nearest_compl {x : Rn n} (hΩ : IsOpen Ω) (hne : Ωᶜ.Nonempty) (hx : x ∈ Ω) :
    ∃ b : Rn n, b ∉ Ω ∧ b ∈ closure Ω ∧ infDist x Ωᶜ = dist x b ∧ 0 < dist x b := by
  obtain ⟨b, hbc, hbd⟩ := hΩ.isClosed_compl.exists_infDist_eq_dist hne x
  have hd0 : 0 < dist x b := dist_pos.2 fun h ↦ hbc (h ▸ hx)
  refine ⟨b, hbc, ?_, hbd, hd0⟩
  refine closure_mono (ball_infDist_compl_subset : ball x (infDist x Ωᶜ) ⊆ Ω) ?_
  rw [closure_ball x (hbd ▸ hd0.ne'), mem_closedBall, dist_comm, ← hbd]

/-! ## The interior ball -/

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

/-- If the ball of centre `x` and radius `dist x b` is in `{ρ < 0}` and `ρ b = 0`, then `x` is on
the inner normal at `b`: otherwise some direction enters the ball and increases `ρ`. -/
private lemma eq_sub_smul_of_ball_subset {ρ : Rn n → ℝ} {A B W : ℝ} (hA0 : 0 < A)
    (hA : ∀ b z : Rn n, ‖b‖ ≤ B → ‖z‖ ≤ 1 → |ρ (b + z) - ρ b - fderiv ℝ ρ b z| ≤ A * ‖z‖ ^ 2)
    {x b ν : Rn n} (hbB : ‖b‖ ≤ B) (hρb : ρ b = 0) (hW : 0 < W) (hν1 : ‖ν‖ = 1)
    (hDν : ∀ z, fderiv ℝ ρ b z = W * inner ℝ ν z) {d : ℝ} (hbd : d = dist x b) (hd0 : 0 < d)
    (hsub : ball x d ⊆ {y | ρ y < 0}) : x = b - d • ν := by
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
  set t : ℝ := min (min (1 / ‖v‖) (d * η / ‖v‖ ^ 2)) (W * η / (2 * A * ‖v‖ ^ 2))
  have ht0 : 0 < t := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have ht1 : t * ‖v‖ ≤ 1 := (le_div_iff₀ hv0).1 ((min_le_left _ _).trans (min_le_left _ _))
  have ht2 : t * ‖v‖ ^ 2 ≤ d * η :=
    (le_div_iff₀ (by positivity)).1 ((min_le_left _ _).trans (min_le_right _ _))
  have ht3 : t * (2 * A * ‖v‖ ^ 2) ≤ W * η :=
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
  have hneg : ρ (b + t • v) < 0 := hsub hmem
  have h4 := (abs_le.1 (hA b (t • v) hbB (htv ▸ ht1))).1
  rw [hρb, sub_zero, htv, hDν, real_inner_smul_right, hνv] at h4
  have h5 : t * (t * (2 * A * ‖v‖ ^ 2)) ≤ t * (W * η) := mul_le_mul_of_nonneg_left ht3 ht0.le
  have h6 : 0 < t * (W * η) := by positivity
  nlinarith

/-- The tangent ball of small radius at a point `b` of `{ρ = 0}`, on the side of the inner normal,
is in `{ρ < 0}`. -/
private lemma ball_sub_smul_subset {ρ : Rn n → ℝ} {A B W c r : ℝ} (hA0 : 0 < A)
    (hA : ∀ b z : Rn n, ‖b‖ ≤ B → ‖z‖ ≤ 1 → |ρ (b + z) - ρ b - fderiv ℝ ρ b z| ≤ A * ‖z‖ ^ 2)
    {b ν : Rn n} (hbB : ‖b‖ ≤ B) (hρb : ρ b = 0) (hW : 0 < W) (hcW : c ≤ W) (hν1 : ‖ν‖ = 1)
    (hDν : ∀ z, fderiv ℝ ρ b z = W * inner ℝ ν z) (hr0 : 0 < r) (hr2 : r ≤ 1 / 2)
    (hr4 : r * (4 * A) ≤ c) : ball (b - r • ν) r ⊆ {y | ρ y < 0} := by
  intro y hy
  set z := y - b with hz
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
    linarith
  have h3 := (abs_le.1 (hA b z hbB hz1)).2
  rw [hρb, sub_zero, hDν, show b + z = y by rw [hz]; abel] at h3
  have h5 : W * (‖z‖ ^ 2 + 2 * r * inner ℝ ν z) < 0 := mul_neg_of_pos_of_neg hW h1
  have h6 : r * (4 * A) * ‖z‖ ^ 2 ≤ W * ‖z‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (hr4.trans hcW) hz2.le
  have h7 : 0 < r * A * ‖z‖ ^ 2 := by positivity
  have h8 : ρ y < 0 := by
    refine lt_of_mul_lt_mul_left (a := 2 * r) ?_ (by positivity)
    have h9 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * r)
    nlinarith
  exact h8

/-- A domain with smooth boundary contains, at each boundary point, a tangent ball of fixed
radius. -/
theorem IsSmoothConvexDomain.exists_interior_ball (hΩ : IsSmoothConvexDomain Ω) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Ω, ∃ a : Rn n, ball a r ⊆ Ω ∧ x ∈ ball a r ∧
      min r (infDist x Ωᶜ) ≤ r - dist x a := by
  obtain ⟨ρ, hρ, hΩρ, hgrad⟩ := hΩ.exists_defining
  have hρc : Continuous ρ := hρ.continuous
  have hΩo : IsOpen Ω := hΩ.isOpen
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
  have hA0 : 0 < A := lt_of_lt_of_le one_pos hA1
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
  obtain ⟨b, hbc, hbcl, hbd, hb0⟩ := exists_nearest_compl hΩo hcompl hx
  rw [← hd] at hbd
  have hd0 : 0 < d := hbd ▸ hb0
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
  have hxb : x = b - d • ν := eq_sub_smul_of_ball_subset hA0 hA hbB hρb hw0 hν1 hDν hbd hd0
    (hΩρ ▸ ball_infDist_compl_subset)
  -- the tangent ball of radius `r`
  have hdist : dist x (b - r • ν) = r - d := by
    rw [dist_eq_norm, hxb, show b - d • ν - (b - r • ν) = (r - d) • ν by
      rw [sub_smul]; abel, norm_smul, hν1, mul_one, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hrd)]
  refine ⟨b - r • ν, ?_, ?_, ?_⟩
  · have hr4 : r * (4 * A) ≤ c := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    exact (ball_sub_smul_subset hA0 hA hbB hρb hw0 hcw hν1 hDν hr0 (min_le_left _ _) hr4).trans
      hΩρ.ge
  · rw [mem_ball, hdist]
    linarith
  · rw [hdist]
    exact (min_le_right _ _).trans (by linarith)

/-! ## The measure and the supporting hyperplane -/

/-- Lebesgue measure on the domain, with weight zero, is a weighted measure on `ℝⁿ`. -/
theorem IsSmoothConvexDomain.isWeightedMeasure (hΩ : IsSmoothConvexDomain Ω) :
    IsWeightedMeasure univ (domainMeasure Ω) fun _ ↦ 0 := by
  have huniv : (Subtype.val ⁻¹' (univ : Set (Rn n)) : Set (univ : Set (Rn n))) = univ := rfl
  refine ⟨⟨?_⟩, ⟨_, hΩ.isCompact_preimage_closure, domainMeasure_compl_closure Ω⟩,
    continuous_const, fun p hp ↦ ?_⟩
  · rw [← huniv, domainMeasure_preimage MeasurableSet.univ, univ_inter]
    exact hΩ.isBounded.measure_lt_top
  · set f : Rn n → ℝ := fun y ↦ MvPolynomial.eval (fun i ↦ y i) p
    have hfc : Continuous f := (MvPolynomial.continuous_eval p).comp (by fun_prop)
    have h1 : ∀ᵐ y ∂volume.restrict Ω, f y = 0 := by
      rw [ae_iff]
      have hm : MeasurableSet {y | ¬f y = 0} :=
        (isClosed_eq hfc continuous_const).measurableSet.compl
      rw [Measure.restrict_apply hm, ← domainMeasure_preimage hm]
      exact ae_iff.1 hp
    have h2 : EqOn f 0 Ω :=
      Measure.eqOn_open_of_ae_eq h1 hΩ.isOpen hfc.continuousOn continuousOn_const
    obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
      (hΩ.isOpen.preimage (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ))) (x₀ : Fin n → ℝ)
      (by simpa using hx₀)
    have hp0 : p = 0 := by
      refine MvPolynomial.funext_set (fun i ↦ ball (x₀ i) ε) (fun i ↦ ?_) fun z hz ↦ ?_
      · rw [Real.ball_eq_Ioo]
        exact Ioo_infinite (by linarith)
      · rw [map_zero]
        exact h2 (hball (by rw [ball_pi _ hε]; exact hz))
    rw [hp0, map_zero]

/-- At the nearest boundary point of `x` the domain has a supporting hyperplane, orthogonal to the
segment from `x`. -/
theorem IsSmoothConvexDomain.exists_support (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    {x : Rn n} (hx : x ∈ Ω) : ∃ b ν : Rn n, ‖ν‖ = 1 ∧ b ∈ closure Ω ∧
      x = b - infDist x Ωᶜ • ν ∧ ∀ y ∈ Ω, inner ℝ (y - b) ν ≤ (0 : ℝ) := by
  have hd0 := hΩ.infDist_pos hn hx
  obtain ⟨b, hbc, hbcl, hbd, -⟩ := exists_nearest_compl hΩ.isOpen (hΩ.compl_nonempty hn) hx
  set d := infDist x Ωᶜ
  have hball : ball x d ⊆ Ω := ball_infDist_compl_subset
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hΩ.convex hΩ.isOpen hbc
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

end RealSampling
