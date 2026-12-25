/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Variety.Envelope
import Pluripotential.Variety.BernsteinWalsh
import Pluripotential.Variety.Density
import Pluripotential.Gram

/-!
# Local boundedness of the envelope

If the functions of the smooth class are uniformly bounded near the good points of a set `S`, they
are locally uniformly bounded on the Zariski closure of `S` (`IsCover.isLocallyBoundedOn`). The
bound is propagated along the sheets with the sub-mean value inequality on circles. See
`blueprint/M19_CompactSmooth.md`, section 4.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {m n : ℕ} {X E S K : Set (Cn m)} {φ : Cn m → ℝ} {π : Cn m →L[ℂ] Cn n}
  {D : MvPolynomial (Fin n) ℂ} {d : ℕ}

/-- The mean of a function on a circle, if the bound is better on an arc. -/
private lemma circle_mean_le {f : ℝ → ℝ} (hf : Continuous f) {δ A c s : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (h1 : ∀ θ, f θ ≤ s + A) (h2 : ∀ θ ∈ Icc 0 δ, f θ ≤ (1 - c) * s + A) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, f θ ≤
      (1 - c * (δ / (2 * Real.pi))) * s + A := by
  have hπ := Real.pi_gt_three
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := hf.intervalIntegrable a b
  have h3 : ∫ θ in (0 : ℝ)..δ, f θ ≤ ∫ _θ in (0 : ℝ)..δ, ((1 - c) * s + A) :=
    intervalIntegral.integral_mono_on hδ.le (hi _ _) intervalIntegrable_const h2
  have h4 : ∫ θ in δ..2 * Real.pi, f θ ≤ ∫ _θ in δ..2 * Real.pi, (s + A) :=
    intervalIntegral.integral_mono_on (by linarith) (hi _ _) intervalIntegrable_const
      fun θ _ ↦ h1 θ
  rw [intervalIntegral.integral_const, smul_eq_mul] at h3 h4
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 δ) (hi δ _), inv_mul_le_iff₀
    (by positivity)]
  have h5 : 2 * Real.pi * ((1 - c * (δ / (2 * Real.pi))) * s + A) =
      2 * Real.pi * (s + A) - c * δ * s := by
    field_simp
    ring
  rw [h5]
  linarith

/-- On `T` the functions of the smooth class are at most `(1 - c) s + C`, if they are at most `s`
on `E`. -/
private def IsGoodBound (X K : Set (Cn m)) (φ : Cn m → ℝ) (E T : Set (Cn m)) (c C : ℝ) : Prop :=
  0 < c ∧ c ≤ 1 ∧ 0 ≤ C ∧ ∀ v ∈ smoothClass K φ, ∀ s, 0 ≤ s → (∀ e ∈ E, v e ≤ s) →
    ∀ x ∈ T ∩ X, v x ≤ (1 - c) * s + C

/-- The points near which there is a good bound. -/
private def goodSet (X K : Set (Cn m)) (φ : Cn m → ℝ) (E : Set (Cn m)) : Set (Cn m) :=
  {y | ∃ U ∈ 𝓝 y, ∃ c C, IsGoodBound X K φ E U c C}

private lemma isOpen_goodSet : IsOpen (goodSet X K φ E) := by
  refine isOpen_iff_mem_nhds.2 fun y ⟨U, hU, h⟩ ↦ ?_
  filter_upwards [eventually_mem_nhds_iff.2 hU] with y' hy' using ⟨U, hy', h⟩

/-- A good bound near every point of a compact set gives one on the set. -/
private lemma exists_isGoodBound_of_isCompact {T₀ : Set (Cn m)} (hT : IsCompact T₀)
    (h : T₀ ⊆ goodSet X K φ E) : ∃ c C, IsGoodBound X K φ E T₀ c C := by
  refine hT.induction_on (p := fun T ↦ ∃ c C, IsGoodBound X K φ E T c C)
    ⟨1, 0, one_pos, le_rfl, le_rfl, fun v _ s _ _ x ⟨hx, _⟩ ↦ hx.elim⟩
    (fun T T' hTT ⟨c, C, h1, h2, h3, h4⟩ ↦ ⟨c, C, h1, h2, h3,
      fun v hv s hs hvs x hx ↦ h4 v hv s hs hvs x ⟨hTT hx.1, hx.2⟩⟩) ?_ fun y hy ↦ ?_
  · rintro T T' ⟨c, C, h1, h2, h3, h4⟩ ⟨c', C', h1', _, _, h4'⟩
    refine ⟨min c c', max C C', lt_min h1 h1', (min_le_left _ _).trans h2,
      h3.trans (le_max_left _ _), fun v hv s hs hvs x hx ↦ ?_⟩
    have k1 := mul_le_mul_of_nonneg_right (min_le_left c c') hs
    have k2 := mul_le_mul_of_nonneg_right (min_le_right c c') hs
    have k3 := le_max_left C C'
    have k4 := le_max_right C C'
    rcases hx with ⟨hx | hx, hxX⟩
    · have := h4 v hv s hs hvs x ⟨hx, hxX⟩
      linarith
    · have := h4' v hv s hs hvs x ⟨hx, hxX⟩
      linarith
  · obtain ⟨U, hU, c, C, h⟩ := h hy
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, c, C, h⟩

/-- **The propagation along a sheet.** A better bound on a small disc of a sheet gives a better
bound at the points of the sheet that are not far. -/
private lemma IsSheets.le_of_le_near {x₀ x' z : Cn n} {R ε c C C₁ s : ℝ}
    {σ : Fin d → Cn n → Cn m} (hσ : IsSheets X π D x₀ R σ) (i : Fin d) {v : Cn m → ℝ}
    (hv : IsSmoothPsh v) (hx' : x' ∈ ball x₀ (R / 4)) (hz : z ∈ ball x₀ (R / 4)) (hε : 0 < ε)
    (hgood : ∀ x ∈ ball x' ε, x ∈ ball x₀ R → v (σ i x) ≤ (1 - c) * s + C)
    (hbd : ∀ x ∈ ball x₀ R, v (σ i x) ≤ s + C₁) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) :
    v (σ i z) ≤ (1 - c * (min 1 (ε / R) / (2 * Real.pi))) * s + (C + C₁) := by
  have hR := hσ.pos
  have hσc : ContinuousOn (σ i) (ball x₀ R) := (hσ.differentiableOn i).continuousOn
  rw [mem_ball] at hx' hz
  have hw : ‖x' - z‖ < R / 2 := by
    rw [← dist_eq_norm]
    have := dist_triangle_right x' z x₀
    linarith
  have hcirc (t : ℂ) (ht : ‖t‖ ≤ 1) : z + t • (x' - z) ∈ ball x₀ R := by
    rw [mem_ball]
    have h1 : dist (z + t • (x' - z)) z ≤ ‖x' - z‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) ht
    have := dist_triangle (z + t • (x' - z)) z x₀
    linarith
  have h1 := (hσ.isSmoothPshOn i hv).le_circle_integral isOpen_ball hcirc
  have hexp (θ : ℝ) := hcirc _ (Complex.norm_exp_ofReal_mul_I θ).le
  refine h1.trans (circle_mean_le ?_ (lt_min one_pos (by positivity)) (min_le_left _ _)
    (fun θ ↦ ?_) fun θ hθ ↦ ?_)
  · exact hv.contDiff.continuous.comp (hσc.comp_continuous (by fun_prop) hexp)
  · have := hbd _ (hexp θ)
    linarith
  · have h2 : z + Complex.exp (θ * Complex.I) • (x' - z) ∈ ball x' ε := by
      rw [mem_ball, dist_eq_norm, show z + Complex.exp (θ * Complex.I) • (x' - z) - x' =
        (Complex.exp (θ * Complex.I) - 1) • (x' - z) by rw [sub_smul, one_smul]; abel, norm_smul]
      have h3 : ‖Complex.exp (θ * Complex.I) - 1‖ ≤ θ := by
        have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
        rw [mul_comm, Real.norm_of_nonneg hθ.1] at this
        exact this
      have h4 : θ * R ≤ ε := (le_div_iff₀ hR).1 (hθ.2.trans (min_le_right _ _))
      have h5 := mul_le_mul h3 hw.le (norm_nonneg _) hθ.1
      have := mul_nonneg hθ.1 hR.le
      linarith
    have := hgood _ h2 (hexp θ)
    linarith

/-- The points of the good part near which there is a bound `v ≤ (1 - c) s + C` are a closed subset
of the good part. -/
private lemma IsCover.mem_goodSet_of_mem_closure (hX : IsCover X π D d) {L : Cn n → ℝ}
    (hL : Continuous L) (hL0 : ∀ x, 0 ≤ L x)
    (hBW : ∀ v ∈ smoothClass K φ, ∀ s, (∀ e ∈ E, v e ≤ s) →
      ∀ y ∈ goodPart X π D, v y ≤ s + L (π y))
    {y : Cn m} (hy : y ∈ goodPart X π D)
    (hyc : y ∈ closure (goodPart X π D ∩ goodSet X K φ E)) : y ∈ goodSet X K φ E := by
  obtain ⟨R, σ, i, hσ, hyb, hi⟩ := hX.exists_sheet hy
  have hR := hσ.pos
  obtain ⟨O, hO, hσO⟩ := (hσ.isHolChart i).exists_isOpen
  set V : Set (Cn m) := O ∩ π ⁻¹' ball (π y) (R / 4)
  have hV : V ∈ 𝓝 y :=
    (hO.inter (isOpen_ball.preimage π.continuous)).mem_nhds
      ⟨(hσO.subset ⟨_, hyb, hi⟩).2, mem_ball_self (by positivity)⟩
  have hVσ {x} (hx : x ∈ V) (hxX : x ∈ X) : σ i (π x) = x := by
    obtain ⟨w, hw, rfl⟩ := hσO.superset ⟨hxX, hx.1⟩
    rw [hσ.proj i w hw]
  obtain ⟨y', hy'V, hy'g, U, hU, c, C, hc, hc1, hC, hP⟩ := mem_closure_iff_nhds.1 hyc V hV
  have hsub : ball (π y) (R / 4) ⊆ ball (π y) R := ball_subset_ball (by linarith)
  have hy' : σ i (π y') = y' := hVσ hy'V hy'g.1
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, ∀ x ∈ ball (π y') ε, σ i x ∈ U := by
    have h1 : ContinuousAt (σ i) (π y') :=
      (hσ.differentiableOn i).continuousOn.continuousAt (isOpen_ball.mem_nhds (hsub hy'V.2))
    exact Metric.eventually_nhds_iff_ball.1 (h1.preimage_mem_nhds (hy'.symm ▸ hU))
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, ∀ x ∈ closedBall (π y) R, L x ≤ C₁ := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall (π y) R).bddAbove_image hL.continuousOn
    exact ⟨B, fun x hx ↦ hB (mem_image_of_mem _ hx)⟩
  have hC₁0 : 0 ≤ C₁ := (hL0 _).trans (hC₁ (π y) (mem_closedBall_self hR.le))
  have hπ := Real.pi_gt_three
  have : 0 < min 1 (ε / R) := lt_min one_pos (by positivity)
  have hδπ : min 1 (ε / R) / (2 * Real.pi) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [min_le_left 1 (ε / R)]
  refine ⟨V, hV, c * (min 1 (ε / R) / (2 * Real.pi)), C + C₁, by positivity,
    (mul_le_of_le_one_right hc.le hδπ).trans hc1, by positivity, fun v hv s hs hvs x hx ↦ ?_⟩
  rw [← hVσ hx.1 hx.2]
  refine hσ.le_of_le_near i hv.1 hy'V.2 hx.1.2 hε
    (fun w hw hwR ↦ hP v hv s hs hvs _ ⟨hεU _ hw, (hσ.mem_goodPart i hwR).1⟩)
    (fun w hw ↦ ?_) hC hC₁0
  have h3 := hBW v hv s hvs _ (hσ.mem_goodPart i hw)
  rw [hσ.proj i _ hw] at h3
  linarith [hC₁ _ (ball_subset_closedBall hw)]

/-- There is a compact set of good points over a closed ball. -/
private lemma IsCover.exists_isCompact_over_ball (hX : IsCover X π D d) :
    ∃ (a : Cn n) (r : ℝ), 0 < r ∧ IsCompact (X ∩ π ⁻¹' closedBall a r) ∧
      X ∩ π ⁻¹' closedBall a r ⊆ goodPart X π D := by
  have hDo : IsOpen {x : Cn n | polyEval D x ≠ 0} := isOpen_ne.preimage (continuous_polyEval D)
  obtain ⟨a, r, hr, har⟩ : ∃ (a : Cn n) (r : ℝ), 0 < r ∧
      ∀ x ∈ closedBall a r, polyEval D x ≠ 0 := by
    obtain ⟨y, hy, -⟩ := hX.exists_mem_goodPart 0 one_pos
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hDo _ hy.2
    exact ⟨π y, r / 2, half_pos hr, fun x hx ↦ h (closedBall_subset_ball (half_lt_self hr) hx)⟩
  refine ⟨a, r, hr, ?_, fun y hy ↦ ⟨hy.1, har _ hy.2⟩⟩
  obtain ⟨C, hC⟩ := hX.exists_norm_le
  refine Metric.isCompact_of_isClosed_isBounded
    (hX.isClosed.inter (isClosed_closedBall.preimage π.continuous))
    (isBounded_iff_forall_norm_le.2 ⟨|C| * (1 + (‖a‖ + r)), fun y hy ↦ (hC y hy.1).trans ?_⟩)
  have h1 : ‖π y‖ ≤ ‖a‖ + r := by
    have h2 := norm_le_norm_add_norm_sub' (π y) a
    have h3 := mem_closedBall_iff_norm.1 hy.2
    linarith
  calc C * (1 + ‖π y‖) ≤ |C| * (1 + ‖π y‖) := by gcongr; exact le_abs_self C
    _ ≤ _ := by gcongr

/-- **Proposition 4.1.** If the functions of the smooth class are uniformly bounded near each good
point of `S`, and these points are dense in `S`, then the functions are locally uniformly bounded on
the Zariski closure of `S`. -/
theorem IsCover.isLocallyBoundedOn (hX : IsCover (zariskiHull S) π D d)
    (hS : S ⊆ closure (S ∩ goodPart (zariskiHull S) π D))
    (hb : ∀ y ∈ S ∩ goodPart (zariskiHull S) π D, ∃ U ∈ 𝓝 y, ∃ B : ℝ, ∀ x ∈ U ∩ zariskiHull S,
      ∀ v ∈ smoothClass K φ, v x ≤ B) : IsLocallyBoundedOn (zariskiHull S) K φ := by
  set X := zariskiHull S
  obtain ⟨a, r, hr, hEc, hEg⟩ := hX.exists_isCompact_over_ball
  set E : Set (Cn m) := X ∩ π ⁻¹' closedBall a r
  set L : Cn n → ℝ := fun x ↦ 2 * Real.log (max 1 (‖x - a‖ / r))
  have hL : Continuous L :=
    continuous_const.mul (Continuous.log (by fun_prop) fun x ↦ (lt_max_of_lt_left one_pos).ne')
  have hL0 (x) : 0 ≤ L x := mul_nonneg zero_le_two (Real.log_nonneg (le_max_left _ _))
  have hBW : ∀ v ∈ smoothClass K φ, ∀ s, (∀ e ∈ E, v e ≤ s) →
      ∀ y ∈ goodPart X π D, v y ≤ s + L (π y) := fun v hv s hs y hy ↦
    hX.le_add_log hv.1 hv.2.1 hr (fun y' hy' hya ↦ hs y' ⟨hy'.1, hya⟩) hy
  have hcl : goodPart X π D ∩ closure (goodPart X π D ∩ goodSet X K φ E) ⊆
      goodPart X π D ∩ goodSet X K φ E :=
    fun y hy ↦ ⟨hy.1, hX.mem_goodSet_of_mem_closure hL hL0 hBW hy.1 hy.2⟩
  have hSO : S ∩ goodPart X π D ⊆ goodPart X π D ∩ goodSet X K φ E := by
    rintro y ⟨hyS, hyg⟩
    obtain ⟨U, hU, B, hB⟩ := hb y ⟨hyS, hyg⟩
    refine ⟨hyg, U, hU, 1, max B 0, one_pos, le_rfl, le_max_right _ _, fun v hv s _ _ x hx ↦ ?_⟩
    have := hB x hx v hv
    have := le_max_left B 0
    linarith
  have key := hX.zariskiHull_subset_closure hS ⟨_, isOpen_goodSet, rfl⟩ hcl hSO
  obtain ⟨c, C, hc, -, hC, hP⟩ := exists_isGoodBound_of_isCompact (X := X) (K := K) (φ := φ)
    (E := E) hEc fun y hy ↦ (hcl ⟨hEg hy, key (hEg hy).1⟩).2
  have hsup {v : Cn m → ℝ} (hv : v ∈ smoothClass K φ) : ∀ e ∈ E, v e ≤ C / c := by
    intro e he
    obtain ⟨e₀, he₀, hmax⟩ := hEc.exists_isMaxOn ⟨e, he⟩ hv.1.contDiff.continuous.continuousOn
    refine (hmax he).trans ?_
    rcases le_or_gt (v e₀) 0 with h | h
    · exact h.trans (by positivity)
    · have h1 := hP v hv _ h.le (fun e he ↦ hmax he) e₀ ⟨he₀, he₀.1⟩
      rw [le_div_iff₀ hc]
      linarith
  intro y _
  refine ⟨{x | L (π x) < L (π y) + 1}, (hL.comp π.continuous).continuousAt.eventually_lt_const
    (lt_add_one _), C / c + (L (π y) + 1), fun x hx v hv ↦ ?_⟩
  have h1 : IsClosed {x | v x ≤ C / c + L (π x)} :=
    isClosed_le hv.1.contDiff.continuous (continuous_const.add (hL.comp π.continuous))
  have h2 : v x ≤ C / c + L (π x) := h1.closure_subset_iff.2
    (fun z (hz : z ∈ goodPart X π D ∩ goodSet X K φ E) ↦ hBW v hv _ (hsup hv) z hz.1) (key hx.2)
  have h3 : L (π x) < L (π y) + 1 := hx.1
  linarith

end Pluripotential
