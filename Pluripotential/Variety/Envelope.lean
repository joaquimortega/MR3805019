/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Regularization
public import Pluripotential.Variety.BernsteinWalsh
import Mathlib.Topology.Semicontinuity.Lindelof

/-!
# The envelope on a variety

The envelope of a continuous function `φ` on a compact subset `K` of `X`: growth, increasing
sequences that converge to it at all the points of `X`, the regularized envelope in the charts. The
envelope need not be continuous. See `blueprint/M18_Varieties.md`, section 4.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {m n : ℕ}

variable {X : Set (Cn m)} {π : Cn m →L[ℂ] Cn n} {D : MvPolynomial (Fin n) ℂ} {d : ℕ}

variable {K : Set (Cn m)} {φ : Cn m → ℝ}

theorem smoothClass_nonempty (hK : IsCompact K) (hφ : Continuous φ) :
    (smoothClass K φ).Nonempty := by
  obtain ⟨b, hb⟩ := hK.bddBelow_image (hφ.sub contDiff_logWeight.continuous).continuousOn
  refine ⟨fun z ↦ logWeight z + (b - 1), isSmoothPsh_logWeight.add_const _,
    ⟨b - 1, fun z ↦ by rw [one_mul]⟩, ⟨1 - b, fun z ↦ by linarith⟩, fun x hx ↦ ?_⟩
  have h : b ≤ φ x - logWeight x := hb (mem_image_of_mem _ hx)
  linarith

/-- The class is convex. -/
theorem smoothClass_combo {u v : Cn m → ℝ} (hu : u ∈ smoothClass K φ) (hv : v ∈ smoothClass K φ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (fun y ↦ s * u y + t * v y) ∈ smoothClass K φ := by
  obtain ⟨hus, ⟨Cu, hug⟩, ⟨Du, hul⟩, huK⟩ := hu
  obtain ⟨hvs, ⟨Cv, hvg⟩, ⟨Dv, hvl⟩, hvK⟩ := hv
  have key : ∀ a b c : ℝ, s * (a + b) + t * (a + c) = a + (s * b + t * c) := fun a b c ↦ by
    linear_combination a * hst
  refine ⟨hus.combo hvs hs ht, ⟨s * Cu + t * Cv, fun z ↦ ?_⟩, ⟨s * Du + t * Dv, fun z ↦ ?_⟩,
    fun x hx ↦ ?_⟩
  · rw [← key]
    exact add_le_add (mul_le_mul_of_nonneg_left (hug z) hs) (mul_le_mul_of_nonneg_left (hvg z) ht)
  · have h := key (logWeight z) (-Du) (-Dv)
    have h1 := mul_le_mul_of_nonneg_left (hul z) hs
    have h2 := mul_le_mul_of_nonneg_left (hvl z) ht
    simp only [← sub_eq_add_neg] at h
    linarith
  · exact (convex_Iio (φ x)) (huK x hx) (hvK x hx) hs ht hst

/-- Smooth convex functions that are uniformly close to `max s 0`, with derivative between `0` and
`1`. -/
private theorem exists_smooth_convex_near_pos_part : ∃ B : ℝ, 0 ≤ B ∧ ∀ δ > (0 : ℝ),
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ s, 0 ≤ deriv θ s) ∧ (∀ s, deriv θ s ≤ 1) ∧
      (∀ s, 0 ≤ deriv (deriv θ) s) ∧ ∀ s, max s 0 ≤ θ s ∧ θ s ≤ max s 0 + δ * B := by
  obtain ⟨θ, hθ, h0, h1, h2, hm1, hp1, hmax⟩ := exists_smooth_convex_pos_part
  -- θ ≤ max s 0 + B
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ s, θ s ≤ max s 0 + B := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).bddAbove_image
      hθ.continuous.continuousOn
    refine ⟨max B 0, fun s ↦ ?_⟩
    rcases le_total s (-1) with h | h
    · rw [hm1 s h]; positivity
    rcases le_total 1 s with h' | h'
    · rw [hp1 s h']; exact le_add_of_le_of_nonneg (le_max_left _ _) (le_max_right _ _)
    · exact (hB ⟨s, ⟨h, h'⟩, rfl⟩).trans ((le_max_left _ _).trans
        (le_add_of_nonneg_left (le_max_right _ _)))
  have hB0 : 0 ≤ B := by have := (hmax 0).trans (hB 0); simp at this; linarith
  refine ⟨B, hB0, fun δ hδ ↦ ?_⟩
  have hdθ : Differentiable ℝ θ := hθ.differentiable (by simp)
  have hdθ2 : Differentiable ℝ (deriv θ) :=
    ((contDiff_infty_iff_deriv.1 hθ).2).differentiable (by simp)
  have hder : deriv (fun s ↦ δ * θ (s / δ)) = fun s ↦ deriv θ (s / δ) := by
    funext s
    have := ((hdθ (s / δ)).hasDerivAt.comp s ((hasDerivAt_id s).div_const δ)).const_mul δ
    refine this.deriv.trans ?_
    field_simp
  have hder2 : deriv (deriv fun s ↦ δ * θ (s / δ)) = fun s ↦ deriv (deriv θ) (s / δ) / δ := by
    rw [hder]
    funext s
    have := (hdθ2 (s / δ)).hasDerivAt.comp s ((hasDerivAt_id s).div_const δ)
    refine this.deriv.trans ?_
    field_simp
  refine ⟨fun s ↦ δ * θ (s / δ), by fun_prop, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
  · rw [hder]; exact h0 _
  · rw [hder]; exact h1 _
  · rw [hder2]; exact div_nonneg (h2 _) hδ.le
  · have e : δ * max (s / δ) 0 = max s 0 := by
      rw [mul_max_of_nonneg _ _ hδ.le, mul_div_cancel₀ _ hδ.ne', mul_zero]
    rw [← e, ← mul_add]
    exact ⟨mul_le_mul_of_nonneg_left (hmax _) hδ.le, mul_le_mul_of_nonneg_left (hB _) hδ.le⟩

/-- The class is directed, also with functions `u` without a lower bound. -/
theorem exists_max_le_smoothClass (hK : IsCompact K) (hφ : Continuous φ) {u v : Cn m → ℝ}
    (hu : IsSmoothPsh u) (hug : HasLogGrowth 1 u) (huK : ∀ x ∈ K, u x < φ x)
    (hv : v ∈ smoothClass K φ) :
    ∃ w ∈ smoothClass K φ, ∀ y, max (u y) (v y) ≤ w y := by
  obtain ⟨hvs, ⟨Cv, hvg⟩, ⟨Cl, hvl⟩, hvK⟩ := hv
  obtain ⟨Cu, hug⟩ := hug
  obtain ⟨B, hB0, hB⟩ := exists_smooth_convex_near_pos_part
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ > (0 : ℝ), ∀ x ∈ K, max (u x) (v x) + δ * B < φ x := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun x hx ↦ hx.elim⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne
      ((hφ.sub (hu.contDiff.continuous.max hvs.contDiff.continuous)).continuousOn)
    have hpos : 0 < φ x₀ - max (u x₀) (v x₀) := sub_pos.2 (max_lt (huK _ hx₀) (hvK _ hx₀))
    refine ⟨(φ x₀ - max (u x₀) (v x₀)) / (2 * (B + 1)), by positivity, fun x hx ↦ ?_⟩
    have h := hmin hx
    have h3 : (φ x₀ - max (u x₀) (v x₀)) / (2 * (B + 1)) * B <
        φ x₀ - max (u x₀) (v x₀) := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    change φ x₀ - max (u x₀) (v x₀) ≤ φ x - max (u x) (v x) at h
    linarith
  -- the function v + θ (u - v)
  obtain ⟨θ, hθ, h0, h1, h2, hθB⟩ := hB δ hδ
  have key : ∀ y, max (u y) (v y) ≤ v y + θ (u y - v y) ∧
      v y + θ (u y - v y) ≤ max (u y) (v y) + δ * B := by
    intro y
    have e : v y + max (u y - v y) 0 = max (u y) (v y) := by
      rw [← max_add_add_left]
      simp
    have := hθB (u y - v y)
    constructor <;> linarith
  refine ⟨fun y ↦ v y + θ (u y - v y), ⟨hvs.regularizedMax hu hθ h0 h1 h2,
    ⟨max Cu Cv + δ * B, fun z ↦ ?_⟩, ⟨Cl, fun y ↦ ?_⟩, fun x hx ↦ ?_⟩, fun y ↦ (key y).1⟩
  · refine (key z).2.trans ?_
    have a1 := hug z
    have a2 := hvg z
    have := max_le (a1.trans (add_le_add_right (le_max_left Cu Cv) _))
      (a2.trans (add_le_add_right (le_max_right Cu Cv) _))
    linarith
  · exact (hvl y).trans ((le_max_right _ _).trans (key y).1)
  · exact (key x).2.trans_lt (hδK x hx)

theorem envelope_le_of_mem (hK : IsCompact K) (hφ : Continuous φ) {x : Cn m} (hx : x ∈ K) :
    envelope K φ x ≤ φ x := by
  refine csSup_le ((smoothClass_nonempty hK hφ).image _) ?_
  rintro _ ⟨v, hv, rfl⟩
  exact (hv.2.2.2 x hx).le

/-- At the points of `X` the supremum in the definition of the envelope is that of a bounded
set. -/
private theorem IsLocallyBoundedOn.bddAbove (hb : IsLocallyBoundedOn X K φ) {y : Cn m}
    (hy : y ∈ X) : BddAbove ((fun v ↦ v y) '' smoothClass K φ) := by
  obtain ⟨U, hU, B, hB⟩ := hb y hy
  refine ⟨B, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact hB y ⟨mem_of_mem_nhds hU, hy⟩ v hv

theorem IsLocallyBoundedOn.le_envelope (hb : IsLocallyBoundedOn X K φ) {v : Cn m → ℝ}
    (hv : v ∈ smoothClass K φ) {y : Cn m} (hy : y ∈ X) : v y ≤ envelope K φ y := by
  exact le_csSup (hb.bddAbove hy) (mem_image_of_mem _ hv)

/-- The envelope is locally bounded above on `X`. -/
private theorem IsLocallyBoundedOn.exists_envelope_le (hb : IsLocallyBoundedOn X K φ)
    (hK : IsCompact K) (hφ : Continuous φ) {y : Cn m} (hy : y ∈ X) :
    ∃ U ∈ 𝓝 y, ∃ B : ℝ, ∀ x ∈ U ∩ X, envelope K φ x ≤ B := by
  obtain ⟨U, hU, B, hB⟩ := hb y hy
  refine ⟨U, hU, B, fun x hx ↦ csSup_le ((smoothClass_nonempty hK hφ).image _) ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact hB x hx v hv

/-- The envelope is above the functions of logarithmic growth that are smaller than `φ` on `K`. -/
theorem IsLocallyBoundedOn.le_envelope_of_lt (hb : IsLocallyBoundedOn X K φ) (hK : IsCompact K)
    (hφ : Continuous φ) {u : Cn m → ℝ} (hu : IsSmoothPsh u) (hug : HasLogGrowth 1 u)
    (huK : ∀ x ∈ K, u x < φ x) {y : Cn m} (hy : y ∈ X) : u y ≤ envelope K φ y := by
  obtain ⟨v, hv⟩ := smoothClass_nonempty hK hφ
  obtain ⟨w, hw, h⟩ := exists_max_le_smoothClass hK hφ hu hug huK hv
  exact ((le_max_left _ _).trans (h y)).trans (hb.le_envelope hw hy)

theorem IsLocallyBoundedOn.envelope_le_envelopeReg (hb : IsLocallyBoundedOn X K φ)
    (hK : IsCompact K) (hφ : Continuous φ) {y : Cn m} (hy : y ∈ X) :
    envelope K φ y ≤ envelopeReg X K φ y := by
  obtain ⟨U, hU, B, hB⟩ := hb.exists_envelope_le hK hφ hy
  refine le_limsup_of_frequently_le (fun h ↦ ?_) ⟨B, ?_⟩
  · exact h.self_of_nhdsWithin hy le_rfl
  · rw [eventually_map]
    exact mem_of_superset (inter_mem_nhdsWithin X hU) fun x hx ↦ hB x ⟨hx.2, hx.1⟩

/-- The envelope is lower semicontinuous on `X`. -/
theorem IsLocallyBoundedOn.lowerSemicontinuousOn_envelope (hb : IsLocallyBoundedOn X K φ)
    (hK : IsCompact K) (hφ : Continuous φ) : LowerSemicontinuousOn (envelope K φ) X := by
  intro y _ a ha
  obtain ⟨_, ⟨v, hv, rfl⟩, hav⟩ := exists_lt_of_lt_csSup ((smoothClass_nonempty hK hφ).image _) ha
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (hv.1.contDiff.continuous.continuousAt.eventually_const_lt hav)] with x hx h
  exact h.trans_le (hb.le_envelope hv hx)

/-- There is a sequence in the class whose supremum on `X` is the envelope. -/
private theorem IsLocallyBoundedOn.exists_seq_isLUB (hb : IsLocallyBoundedOn X K φ)
    (hK : IsCompact K) (hφ : Continuous φ) :
    ∃ f : ℕ → Cn m → ℝ, (∀ j, f j ∈ smoothClass K φ) ∧
      ∀ y ∈ X, ∀ b, (∀ j, f j y ≤ b) → envelope K φ y ≤ b := by
  have hne := smoothClass_nonempty hK hφ
  rcases X.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨fun _ ↦ hne.some, fun _ ↦ hne.some_mem, fun y hy ↦ hy.elim⟩
  have hL : IsLUB ((X.domRestrict : (Cn m → ℝ) → X → ℝ) '' smoothClass K φ)
      (X.domRestrict (envelope K φ)) := by
    refine isLUB_pi.2 fun y ↦ ?_
    rw [image_image]
    exact isLUB_csSup (hne.image _) (hb.bddAbove y.property)
  obtain ⟨T, hT, hTc, hTL⟩ := exists_countable_lowerSemicontinuous_isLUB (by
    rintro _ ⟨v, hv, rfl⟩
    exact (hv.1.contDiff.continuous.comp continuous_subtypeVal).lowerSemicontinuous) hL
  have hTne : T.Nonempty := (isLUB_pi.1 hTL ⟨y₀, hy₀⟩).nonempty.of_image
  obtain ⟨g, rfl⟩ := hTc.exists_eq_range hTne
  choose f hf hfg using fun j ↦ hT (mem_range_self j)
  refine ⟨f, hf, fun y hy b h ↦ (isLUB_pi.1 hTL ⟨y, hy⟩).2 ?_⟩
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  rw [← hfg]
  exact h j

/-- An increasing sequence in the class that converges to the envelope at all the points of
`X`. -/
theorem IsLocallyBoundedOn.exists_monotone_tendsto (hb : IsLocallyBoundedOn X K φ)
    (hK : IsCompact K) (hφ : Continuous φ) :
    ∃ v : ℕ → Cn m → ℝ, (∀ j, v j ∈ smoothClass K φ) ∧ (∀ y, Monotone fun j ↦ v j y) ∧
      ∀ y ∈ X, Tendsto (fun j ↦ v j y) atTop (𝓝 (envelope K φ y)) := by
  obtain ⟨f, hf, hfV⟩ := hb.exists_seq_isLUB hK hφ
  choose g hg using fun (j : ℕ) (v : smoothClass K φ) ↦
    exists_max_le_smoothClass hK hφ (hf j).1 (hf j).2.1 (hf j).2.2.2 v.property
  let v : ℕ → smoothClass K φ := fun j ↦
    Nat.rec ⟨f 0, hf 0⟩ (fun j v ↦ ⟨g (j + 1) v, (hg (j + 1) v).1⟩) j
  have hsucc : ∀ j y, max (f (j + 1) y) ((v j).val y) ≤ (v (j + 1)).val y :=
    fun j ↦ (hg (j + 1) (v j)).2
  have hfv : ∀ j y, f j y ≤ (v j).val y := fun j y ↦ by
    cases j with
    | zero => exact le_rfl
    | succ j => exact (le_max_left _ _).trans (hsucc j y)
  have hmono : ∀ y, Monotone fun j ↦ (v j).val y := fun y ↦
    monotone_nat_of_le_succ fun j ↦ (le_max_right _ _).trans (hsucc j y)
  refine ⟨fun j ↦ (v j).val, fun j ↦ (v j).property, hmono, fun y hy ↦
    tendsto_atTop_isLUB (hmono y) ⟨?_, fun b h ↦ hfV y hy b fun j ↦
      (hfv j y).trans (h (mem_range_self j))⟩⟩
  rintro _ ⟨j, rfl⟩
  exact hb.le_envelope (v j).property hy

theorem IsLocallyBoundedOn.aestronglyMeasurable_envelope (hb : IsLocallyBoundedOn X K φ)
    (hK : IsCompact K) (hφ : Continuous φ) {ρ : Measure (Cn m)} (hρ : ρ Xᶜ = 0) :
    AEStronglyMeasurable (envelope K φ) ρ := by
  obtain ⟨v, hv, -, hlim⟩ := hb.exists_monotone_tendsto hK hφ
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun j ↦ (hv j).1.contDiff.continuous.aestronglyMeasurable) ?_
  filter_upwards [mem_ae_iff.2 hρ] with y hy using hlim y hy

/-- The functions of the class are uniformly bounded above on the compact subsets of `X`. -/
private theorem IsLocallyBoundedOn.exists_le_of_isCompact (hb : IsLocallyBoundedOn X K φ)
    {S : Set (Cn m)} (hS : IsCompact S) (hSX : S ⊆ X) :
    ∃ B : ℝ, ∀ y ∈ S, ∀ v ∈ smoothClass K φ, v y ≤ B := by
  refine hS.induction_on (p := fun S ↦ ∃ B : ℝ, ∀ y ∈ S, ∀ v ∈ smoothClass K φ, v y ≤ B)
    ⟨0, fun y hy ↦ hy.elim⟩ (fun s t hst ⟨B, hB⟩ ↦ ⟨B, fun y hy ↦ hB y (hst hy)⟩) ?_ fun y hy ↦ ?_
  · rintro s t ⟨B, hB⟩ ⟨B', hB'⟩
    refine ⟨max B B', fun y hy v hv ↦ ?_⟩
    rcases hy with hy | hy
    · exact (hB y hy v hv).trans (le_max_left _ _)
    · exact (hB' y hy v hv).trans (le_max_right _ _)
  · obtain ⟨U, hU, B, hB⟩ := hb y (hSX hy)
    exact ⟨S ∩ U, inter_mem_nhdsWithin S hU, B, fun x hx ↦ hB x ⟨hx.2, hSX hx.1⟩⟩

/-- The envelope has logarithmic growth on the good part. -/
theorem IsCover.exists_envelope_le (hX : IsCover X π D d) (hK : IsCompact K) (hφ : Continuous φ)
    (hb : IsLocallyBoundedOn X K φ) :
    ∃ C : ℝ, ∀ y ∈ goodPart X π D, envelope K φ y ≤ logWeight y + C := by
  obtain ⟨A, hA⟩ := hX.exists_norm_le
  have hS : IsCompact (X ∩ π ⁻¹' closedBall 0 1) := by
    refine isCompact_of_isClosed_isBounded
      (hX.isClosed.inter (isClosed_closedBall.preimage π.continuous))
      (isBounded_iff_forall_norm_le.2 ⟨|A| * (1 + 1), fun y hy ↦ (hA y hy.1).trans ?_⟩)
    have h : ‖π y‖ ≤ 1 := mem_closedBall_zero_iff.1 hy.2
    exact mul_le_mul (le_abs_self A) (by linarith) (by positivity) (abs_nonneg A)
  obtain ⟨B, hB⟩ := hb.exists_le_of_isCompact hS inter_subset_left
  refine ⟨B + Real.log (1 + ‖π‖ ^ 2), fun y hy ↦
    csSup_le ((smoothClass_nonempty hK hφ).image _) ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  refine (hX.le_add_log hv.1 hv.2.1 one_pos (fun x hx hx1 ↦ hB x ⟨hx.1, hx1⟩ v hv) hy).trans ?_
  have h1 : 2 * Real.log (max 1 (‖π y - 0‖ / 1)) ≤ Real.log ((1 + ‖π‖ ^ 2) * (1 + ‖y‖ ^ 2)) := by
    rw [sub_zero, div_one, ← Nat.cast_two, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    have h2 : ‖π y‖ ^ 2 ≤ ‖π‖ ^ 2 * ‖y‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (π.le_opNorm y) 2
    rcases max_cases 1 ‖π y‖ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
      nlinarith [sq_nonneg ‖π‖, sq_nonneg ‖y‖]
  rw [Real.log_mul (by positivity) (by positivity)] at h1
  rw [logWeight]
  linarith

/-- A regular chart is a homeomorphism onto an open subset of `X`. -/
private theorem IsHolChart.map_nhds {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n}
    (hF : IsHolChart X W F h) {w : Cn n} (hw : w ∈ W) : map F (𝓝 w) = 𝓝[X] (F w) := by
  obtain ⟨U, hU, hFU⟩ := hF.exists_isOpen
  have hc : ContinuousAt F w := (hF.differentiableOn.differentiableAt
    (hF.isOpen.mem_nhds hw)).continuousAt
  have hmem : ∀ x ∈ W, F x ∈ X ∩ U := fun x hx ↦ hFU ▸ mem_image_of_mem F hx
  refine le_antisymm (tendsto_nhdsWithin_iff.2 ⟨hc, ?_⟩) fun s hs ↦ ?_
  · filter_upwards [hF.isOpen.mem_nhds hw] with x hx using (hmem x hx).1
  · have hh : Tendsto h (𝓝[X] (F w)) (𝓝 w) := by
      have h1 := hF.continuousOn (F w) (mem_image_of_mem F hw)
      rw [ContinuousWithinAt, hF.leftInvOn w hw, hFU,
        nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (hmem w hw).2))] at h1
      exact h1
    filter_upwards [hh (mem_map.1 hs), self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (hmem w hw).2)] with y hy hyX hyU
    obtain ⟨x, hx, rfl⟩ : y ∈ F '' W := hFU ▸ ⟨hyX, hyU⟩
    rwa [mem_preimage, mem_preimage, hF.leftInvOn x hx] at hy

/-- The regularized envelope in a regular chart is the upper semicontinuous regularization of the
envelope in the chart. -/
private theorem IsHolChart.envelopeReg_eq {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n}
    (hF : IsHolChart X W F h) {w : Cn n} (hw : w ∈ W) :
    envelopeReg X K φ (F w) = limsup (fun x ↦ envelope K φ (F x)) (𝓝 w) := by
  rw [envelopeReg, ← hF.map_nhds hw]
  rfl

/-- In a regular chart the envelope is the locally bounded limit of an increasing sequence of smooth
plurisubharmonic functions. -/
private theorem IsHolChart.exists_monotone_tendsto (hK : IsCompact K) (hφ : Continuous φ)
    (hb : IsLocallyBoundedOn X K φ) {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n}
    (hF : IsHolChart X W F h) :
    ∃ u : ℕ → Cn n → ℝ, (∀ j, IsSmoothPshOn (u j) W) ∧ (∀ w ∈ W, Monotone fun j ↦ u j w) ∧
      (∀ w ∈ W, Tendsto (fun j ↦ u j w) atTop (𝓝 (envelope K φ (F w)))) ∧
      ∀ w ∈ W, ∃ U ∈ 𝓝 w, ∃ B : ℝ, ∀ x ∈ U, envelope K φ (F x) ≤ B := by
  obtain ⟨v, hv, hmono, hlim⟩ := hb.exists_monotone_tendsto hK hφ
  obtain ⟨U, -, hFU⟩ := hF.exists_isOpen
  have hmem : ∀ x ∈ W, F x ∈ X := fun x hx ↦
    (hFU ▸ mem_image_of_mem F hx : F x ∈ X ∩ U).1
  refine ⟨fun j w ↦ v j (F w), fun j ↦ ((hv j).1.isSmoothPshOn univ).comp isOpen_univ hF.isOpen
    hF.differentiableOn (mapsTo_univ F W), fun w _ ↦ hmono _, fun w hw ↦ hlim _ (hmem w hw),
    fun w hw ↦ ?_⟩
  obtain ⟨U', hU', B, hB⟩ := hb.exists_envelope_le hK hφ (hmem w hw)
  have hc : ContinuousAt F w := (hF.differentiableOn.differentiableAt
    (hF.isOpen.mem_nhds hw)).continuousAt
  exact ⟨F ⁻¹' U' ∩ W, inter_mem (hc hU') (hF.isOpen.mem_nhds hw), B, fun x hx ↦
    hB _ ⟨hx.1, hmem x hx.2⟩⟩

/-- In a regular chart the regularized envelope is equal to the envelope almost everywhere. -/
theorem IsHolChart.ae_envelopeReg_eq (hK : IsCompact K) (hφ : Continuous φ)
    (hb : IsLocallyBoundedOn X K φ) {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n}
    (hF : IsHolChart X W F h) :
    ∀ᵐ w ∂volume.restrict W, envelopeReg X K φ (F w) = envelope K φ (F w) := by
  obtain ⟨u, hu, hmono, hlim, hbd⟩ := hF.exists_monotone_tendsto hK hφ hb
  filter_upwards [ae_limsup_eq hF.isOpen hu hmono hlim hbd,
    ae_restrict_mem hF.isOpen.measurableSet] with w hw hwW
  rw [hF.envelopeReg_eq hwW, hw]

/-- In a regular chart the regularized envelope is, on a small ball around each point, the limit of
a decreasing sequence of smooth plurisubharmonic functions. -/
theorem IsHolChart.exists_antitone_tendsto (hK : IsCompact K) (hφ : Continuous φ)
    (hb : IsLocallyBoundedOn X K φ) {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n}
    (hF : IsHolChart X W F h) {w₀ : Cn n} (hw₀ : w₀ ∈ W) :
    ∃ (r : ℝ) (w : ℕ → Cn n → ℝ) (B : ℝ), 0 < r ∧ ball w₀ r ⊆ W ∧
      (∀ j, IsSmoothPshOn (w j) (ball w₀ r)) ∧ (∀ z ∈ ball w₀ r, Antitone fun j ↦ w j z) ∧
      (∀ j, ∀ z ∈ ball w₀ r, w j z ≤ B) ∧
      ∀ z ∈ ball w₀ r, Tendsto (fun j ↦ w j z) atTop (𝓝 (envelopeReg X K φ (F z))) := by
  obtain ⟨u, hu, hmono, hlim, hbd⟩ := hF.exists_monotone_tendsto hK hφ hb
  obtain ⟨r, w, B, hr, hrW, hw, hanti, hB, ht, -⟩ :=
    exists_antitone_tendsto_limsup hF.isOpen hu hmono hlim hbd hw₀
  refine ⟨r, w, B, hr, hrW, hw, hanti, hB, fun z hz ↦ ?_⟩
  rw [hF.envelopeReg_eq (hrW hz)]
  exact ht z hz

end Pluripotential
