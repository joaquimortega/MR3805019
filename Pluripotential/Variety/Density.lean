/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Variety.Cover
import Pluripotential.Gram
import Pluripotential.Variety.BernsteinWalsh
import Pluripotential.Variety.CoverDim
import Pluripotential.Variety.Trace

/-!
# Density of the good part

A part of the good part of an algebraic set that is open and closed in it, and contains the good
points of a set `S` whose Zariski closure is the algebraic set, is dense
(`IsCover.zariskiHull_subset_closure`). See `blueprint/M19_CompactSmooth.md`, proposition 3.3.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {m n : ℕ} {S Y : Set (Cn m)} {π : Cn m →L[ℂ] Cn n} {D : MvPolynomial (Fin n) ℂ} {d : ℕ}

/-- A polynomial that is `1` at a point and vanishes at finitely many other points. -/
private lemma exists_polyEval_separating {ι : Type*} (I : Finset ι) (η : ι → Cn m) (y : Cn m)
    (h : ∀ i ∈ I, η i ≠ y) :
    ∃ p : MvPolynomial (Fin m) ℂ, polyEval p y = 1 ∧ ∀ i ∈ I, polyEval p (η i) = 0 := by
  have h1 (i : ι) : ∃ p : MvPolynomial (Fin m) ℂ, i ∈ I →
      polyEval p y = 1 ∧ polyEval p (η i) = 0 := by
    by_cases hi : i ∈ I
    · obtain ⟨j, hj⟩ : ∃ j, η i j ≠ y j := by
        by_contra! hc
        exact h i hi (by ext j; exact hc j)
      refine ⟨(.X j - .C (η i j)) * .C ((y j - η i j)⁻¹), fun _ ↦ ⟨?_, ?_⟩⟩
      · simp [polyEval, mul_inv_cancel₀ (sub_ne_zero.2 hj.symm)]
      · simp [polyEval]
    · exact ⟨0, fun h ↦ (hi h).elim⟩
  choose p hp using h1
  refine ⟨∏ i ∈ I, p i, ?_, fun i hi ↦ ?_⟩
  · rw [polyEval, map_prod]
    exact Finset.prod_eq_one fun i hi ↦ (hp i hi).1
  · rw [polyEval, map_prod]
    exact Finset.prod_eq_zero hi (hp i hi).2

/-- A polynomial cut off to an open and closed part of the good part is holomorphic in the
sheets. -/
private lemma differentiableOn_indicator_comp_sheet {X O : Set (Cn m)} (hO : IsOpen O)
    (hOY : goodPart X π D ∩ O = Y) (hYc : goodPart X π D ∩ closure Y ⊆ Y)
    (p : MvPolynomial (Fin m) ℂ) {z : Cn n} {r : ℝ} {σ : Fin d → Cn n → Cn m}
    (hσ : IsSheets X π D z r σ) (i : Fin d) :
    DifferentiableOn ℂ (fun x ↦ Y.indicator (polyEval p) (σ i x)) (ball z r) := by
  have hpd : Differentiable ℂ (polyEval p) := fun w ↦
    (AnalyticOnNhd.eval_mvPolynomial (𝕜 := ℂ) p (WithLp.ofLp w) (mem_univ _)).differentiableAt.comp
      w (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin m ↦ ℂ)).differentiableAt
  intro x hx
  have hd := (hσ.differentiableOn i).differentiableAt (isOpen_ball.mem_nhds hx)
  refine DifferentiableAt.differentiableWithinAt ?_
  have hgood : ∀ᶠ x' in 𝓝 x, σ i x' ∈ goodPart X π D := by
    filter_upwards [isOpen_ball.mem_nhds hx] with x' hx' using hσ.mem_goodPart i hx'
  by_cases hxY : σ i x ∈ Y
  · refine (hpd.differentiableAt.comp x hd).congr_of_eventuallyEq ?_
    have hxO : σ i x ∈ O := (hOY.symm ▸ hxY : _ ∈ goodPart X π D ∩ O).2
    filter_upwards [hgood, hd.continuousAt.preimage_mem_nhds (hO.mem_nhds hxO)] with x' h1 h2
    exact indicator_of_mem (hOY ▸ ⟨h1, h2⟩) _
  · refine (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq ?_
    have hxc : σ i x ∈ (closure Y)ᶜ := fun h1 ↦ hxY (hYc ⟨hσ.mem_goodPart i hx, h1⟩)
    filter_upwards [hd.continuousAt.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hxc)]
      with x' h2
    exact indicator_of_notMem (fun h3 ↦ h2 (subset_closure h3)) _

/-- A polynomial cut off to a set has polynomial growth. -/
private lemma exists_norm_indicator_polyEval_le (p : MvPolynomial (Fin m) ℂ) (Y : Set (Cn m)) :
    ∃ C : ℝ, ∀ y, ‖Y.indicator (polyEval p) y‖ ≤ C * (1 + ‖y‖) ^ p.totalDegree := by
  obtain ⟨A, hA1, hA⟩ := exists_sq_norm_polyEval_le p
  refine ⟨√A, fun y ↦ (norm_indicator_le_norm_self _ _).trans
    ((sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_)⟩
  rw [mul_pow, Real.sq_sqrt (by linarith), ← pow_mul, mul_comm p.totalDegree, pow_mul]
  refine (hA y).trans ?_
  gcongr
  nlinarith [norm_nonneg y]

/-- The points of the fibres have limits along an ultrafilter that converges in the base. -/
private lemma IsCover.exists_tendsto_fibre {X : Set (Cn m)} (hX : IsCover X π D d) {x₀ : Cn n}
    {U : Ultrafilter (Cn n)} (hU : (U : Filter (Cn n)) ≤ 𝓝 x₀) {τ : Cn n → Cn m}
    (hτ : ∀ᶠ x in (U : Filter (Cn n)), τ x ∈ X ∧ π (τ x) = x) : ∃ e, Tendsto τ U (𝓝 e) := by
  obtain ⟨C, hC⟩ := hX.exists_norm_le
  have hK := isCompact_closedBall (0 : Cn m) (|C| * (1 + (‖x₀‖ + 1)))
  have h1 : ∀ᶠ x in (U : Filter (Cn n)), τ x ∈ closedBall (0 : Cn m) (|C| * (1 + (‖x₀‖ + 1))) := by
    filter_upwards [hτ, hU (ball_mem_nhds _ one_pos)] with x hx hx1
    rw [mem_closedBall_zero_iff]
    have h2 := hC _ hx.1
    rw [hx.2] at h2
    have h3 : ‖x‖ ≤ ‖x₀‖ + 1 := by
      have := norm_le_norm_add_norm_sub' x x₀
      rw [mem_ball, dist_eq_norm] at hx1
      linarith
    refine h2.trans ?_
    calc C * (1 + ‖x‖) ≤ |C| * (1 + ‖x‖) := by gcongr; exact le_abs_self C
      _ ≤ _ := by gcongr
  obtain ⟨e, -, he⟩ := hK.ultrafilter_le_nhds (U.map τ) (le_principal_iff.2 h1)
  exact ⟨e, he⟩

/-- The product of the `1 - h` over the fibre tends to `1`, if `p` vanishes at the limits of the
points that stay in `Y`. -/
private lemma tendsto_prod_one_sub_indicator {U : Ultrafilter (Cn n)} {τ : Fin d → Cn n → Cn m}
    {η : Fin d → Cn m} (hη : ∀ i, Tendsto (τ i) U (𝓝 (η i))) {p : MvPolynomial (Fin m) ℂ}
    (hp : ∀ i, (∀ᶠ x in (U : Filter (Cn n)), τ i x ∈ Y) → polyEval p (η i) = 0) :
    Tendsto (fun x ↦ ∏ i, (1 - Y.indicator (polyEval p) (τ i x))) U
      (𝓝 (∏ _i : Fin d, (1 : ℂ))) := by
  refine tendsto_finsetProd _ fun i _ ↦ ?_
  by_cases hi : ∀ᶠ x in (U : Filter (Cn n)), τ i x ∈ Y
  · have h1 : Tendsto (fun x ↦ 1 - polyEval p (τ i x)) U (𝓝 (1 - polyEval p (η i))) :=
      tendsto_const_nhds.sub (((continuous_polyEval p).tendsto _).comp (hη i))
    rw [hp i hi, sub_zero] at h1
    refine h1.congr' (hi.mono fun x hx ↦ ?_)
    exact congrArg (1 - ·) (indicator_of_mem hx _).symm
  · refine tendsto_const_nhds.congr' ?_
    refine (Ultrafilter.eventually_not.2 hi).mono fun x hx ↦ ?_
    change 1 = 1 - Y.indicator (polyEval p) (τ i x)
    rw [indicator_of_notMem hx, sub_zero]

/-- The polynomial `∏ᵢ (1 - h (σᵢ (π y)))`, taken at `p y`, vanishes on the whole algebraic
set. -/
private lemma IsCover.sum_polyEval_mul_pow_eq_zero (hX : IsCover (zariskiHull S) π D d)
    (hS : S ⊆ closure (S ∩ goodPart (zariskiHull S) π D))
    (hY : Y ⊆ goodPart (zariskiHull S) π D) (hSY : S ∩ goodPart (zariskiHull S) π D ⊆ Y)
    {p : MvPolynomial (Fin m) ℂ} {q : ℕ → MvPolynomial (Fin n) ℂ}
    (hq : ∀ (z : Cn n) (r : ℝ) (σ : Fin d → Cn n → Cn m), IsSheets (zariskiHull S) π D z r σ →
      ∀ x ∈ ball z r, ∀ t : ℂ, ∏ i, (t - Y.indicator (polyEval p) (σ i x)) =
        ∑ j ∈ Finset.range (d + 1), polyEval (q j) x * t ^ j) :
    ∀ y ∈ zariskiHull S,
      ∑ j ∈ Finset.range (d + 1), polyEval (q j) (π y) * polyEval p y ^ j = 0 := by
  choose q' _ hq' using fun j ↦ exists_polyEval_comp π (q j)
  set R : MvPolynomial (Fin m) ℂ := ∑ j ∈ Finset.range (d + 1), q' j * p ^ j
  have hR (y) : polyEval R y =
      ∑ j ∈ Finset.range (d + 1), polyEval (q j) (π y) * polyEval p y ^ j := by
    simp only [← hq']
    simp [R, polyEval]
  have hRY : ∀ y ∈ Y, polyEval R y = 0 := by
    intro y hy
    have hyg := hY hy
    obtain ⟨r, σ, hσ⟩ := hX.exists_isSheets _ hyg.2
    have hb := mem_ball_self (x := π y) hσ.pos
    obtain ⟨i, hi⟩ := hσ.surjective y hyg.1 hb
    rw [hR, ← hq _ _ _ hσ _ hb]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [hi, sub_eq_zero]
    exact (indicator_of_mem hy _).symm
  intro y hy
  rw [← hR]
  exact hy R fun z hz ↦ (isClosed_singleton.preimage (continuous_polyEval R)).closure_subset_iff.2
    (fun w hw ↦ hRY w (hSY hw)) (hS hz)

/-- **Proposition 3.3.** A part `Y` of the good part that is open and closed in it and contains the
good points of `S` is dense in the Zariski closure of `S`, if the good points of `S` are dense in
`S`. -/
theorem IsCover.zariskiHull_subset_closure (hX : IsCover (zariskiHull S) π D d)
    (hS : S ⊆ closure (S ∩ goodPart (zariskiHull S) π D))
    (hYo : ∃ U : Set (Cn m), IsOpen U ∧ goodPart (zariskiHull S) π D ∩ U = Y)
    (hYc : goodPart (zariskiHull S) π D ∩ closure Y ⊆ Y)
    (hSY : S ∩ goodPart (zariskiHull S) π D ⊆ Y) : zariskiHull S ⊆ closure Y := by
  classical
  obtain ⟨O, hO, hOY⟩ := hYo
  have hY : Y ⊆ goodPart (zariskiHull S) π D := hOY ▸ inter_subset_left
  intro y₁ hy₁
  by_contra hcl
  obtain ⟨ε, hε, hεY⟩ : ∃ ε > 0, ∀ y ∈ Y, ε ≤ dist y y₁ := by
    rw [Metric.mem_closure_iff] at hcl
    push Not at hcl
    obtain ⟨ε, hε, h⟩ := hcl
    exact ⟨ε, hε, fun y hy ↦ by rw [dist_comm]; exact h y hy⟩
  -- an ultrafilter of points off `{D = 0}` that converges to `π y₁`
  set G : Set (Cn n) := {x | polyEval D x ≠ 0}
  have hne : (𝓝[G] (π y₁)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun r hr ↦ ?_)
    obtain ⟨y, hy, hyb⟩ := hX.exists_mem_goodPart (π y₁) (half_pos hr)
    exact ⟨π y, hy.2, by rw [dist_comm]; exact (mem_closedBall.1 hyb).trans_lt (half_lt_self hr)⟩
  set U : Ultrafilter (Cn n) := Ultrafilter.of (𝓝[G] (π y₁))
  have hU : (U : Filter (Cn n)) ≤ 𝓝[G] (π y₁) := Ultrafilter.of_le _
  have hUG : ∀ᶠ x in (U : Filter (Cn n)), polyEval D x ≠ 0 := hU self_mem_nhdsWithin
  have hUn : (U : Filter (Cn n)) ≤ 𝓝 (π y₁) := hU.trans nhdsWithin_le_nhds
  choose! r σ hσ using hX.exists_isSheets
  have hb {x} (hx : polyEval D x ≠ 0) : x ∈ ball x (r x) := mem_ball_self (hσ x hx).pos
  -- the limits of the points of the fibres, and a polynomial that separates them from `y₁`
  choose η hη using fun i ↦ hX.exists_tendsto_fibre hUn (τ := fun x ↦ σ x i x)
    (hUG.mono fun x hx ↦ ⟨(hσ x hx).mem i x (hb hx), (hσ x hx).proj i x (hb hx)⟩)
  set I : Finset (Fin d) :=
    Finset.univ.filter fun i ↦ ∀ᶠ x in (U : Filter (Cn n)), σ x i x ∈ Y
  have hI (i) (hi : i ∈ I) : η i ≠ y₁ := by
    intro h
    have h1 : ε ≤ dist (η i) y₁ := ge_of_tendsto ((hη i).dist tendsto_const_nhds)
      ((Finset.mem_filter.1 hi).2.mono fun x hx ↦ hεY _ hx)
    rw [h, dist_self] at h1
    exact h1.not_gt hε
  obtain ⟨p, hp1, hp0⟩ := exists_polyEval_separating I η y₁ hI
  obtain ⟨C, hC⟩ := exists_norm_indicator_polyEval_le p Y
  obtain ⟨q, hq⟩ := hX.exists_prod_sub_eq (h := Y.indicator (polyEval p))
    (fun _ _ _ hσ' i ↦ differentiableOn_indicator_comp_sheet hO hOY hYc p hσ' i)
    (C := C) (c := p.totalDegree) fun y _ ↦ hC y
  have h0 := hX.sum_polyEval_mul_pow_eq_zero hS hY hSY hq y₁ hy₁
  rw [hp1] at h0
  -- the limit along the ultrafilter
  have hl1 : Tendsto (fun x ↦ ∑ j ∈ Finset.range (d + 1), polyEval (q j) x * (1 : ℂ) ^ j) U
      (𝓝 (∑ j ∈ Finset.range (d + 1), polyEval (q j) (π y₁) * (1 : ℂ) ^ j)) :=
    tendsto_finsetSum _ fun j _ ↦
      (((continuous_polyEval (q j)).tendsto _).mono_left hUn).mul_const _
  have hl2 := tendsto_prod_one_sub_indicator (Y := Y) (τ := fun i x ↦ σ x i x) hη (p := p)
    fun i hi ↦ hp0 i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
  have hl3 := tendsto_nhds_unique (hl2.congr' (hUG.mono fun x hx ↦
    hq _ _ _ (hσ x hx) x (hb hx) 1)) hl1
  rw [h0] at hl3
  simp at hl3

end Pluripotential
