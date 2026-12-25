/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Variety.BernsteinWalsh
public import Pluripotential.Smoothing

/-!
# The envelope on a variety

The envelope of a continuous function `φ` on a compact subset `K` of `X`: growth, increasing
sequences that converge to it almost everywhere, the regularized envelope in the charts. The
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
  sorry

/-- The class is convex. -/
theorem smoothClass_combo {u v : Cn m → ℝ} (hu : u ∈ smoothClass K φ) (hv : v ∈ smoothClass K φ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (fun y ↦ s * u y + t * v y) ∈ smoothClass K φ := by
  sorry

/-- The class is directed, also with functions `u` without a lower bound. -/
theorem exists_max_le_smoothClass (hK : IsCompact K) (hφ : Continuous φ) {u v : Cn m → ℝ}
    (hu : IsSmoothPsh u) (hug : HasLogGrowth 1 u) (huK : ∀ x ∈ K, u x < φ x)
    (hv : v ∈ smoothClass K φ) :
    ∃ w ∈ smoothClass K φ, ∀ y, max (u y) (v y) ≤ w y := by
  obtain ⟨hvs, ⟨Cv, hvg⟩, ⟨Cl, hvl⟩, hvK⟩ := hv
  obtain ⟨Cu, hug⟩ := hug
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
  -- the function v + δ θ ((u - v) / δ)
  have hθ' : ContDiff ℝ ∞ fun s ↦ δ * θ (s / δ) := by fun_prop
  have hdθ : Differentiable ℝ θ := hθ.differentiable (by simp)
  have hder : deriv (fun s ↦ δ * θ (s / δ)) = fun s ↦ deriv θ (s / δ) := by
    funext s
    have := ((hdθ (s / δ)).hasDerivAt.comp s ((hasDerivAt_id s).div_const δ)).const_mul δ
    refine this.deriv.trans ?_
    field_simp
  have hdθ2 : Differentiable ℝ (deriv θ) :=
    ((contDiff_infty_iff_deriv.1 hθ).2).differentiable (by simp)
  have hder2 : deriv (deriv fun s ↦ δ * θ (s / δ)) = fun s ↦ deriv (deriv θ) (s / δ) / δ := by
    rw [hder]
    funext s
    have := (hdθ2 (s / δ)).hasDerivAt.comp s ((hasDerivAt_id s).div_const δ)
    refine this.deriv.trans ?_
    field_simp
  have key : ∀ y, max (u y) (v y) ≤ v y + δ * θ ((u y - v y) / δ) ∧
      v y + δ * θ ((u y - v y) / δ) ≤ max (u y) (v y) + δ * B := by
    intro y
    have e : v y + δ * max ((u y - v y) / δ) 0 = max (u y) (v y) := by
      rw [mul_max_of_nonneg _ _ hδ.le, mul_div_cancel₀ _ hδ.ne', mul_zero, ← max_add_add_left]
      simp
    constructor
    · rw [← e]; gcongr; exact hmax _
    · rw [← e, add_assoc, ← mul_add]; gcongr; exact hB _
  refine ⟨fun y ↦ v y + δ * θ ((u y - v y) / δ), ⟨hvs.regularizedMax hu hθ' (fun s ↦ ?_)
    (fun s ↦ ?_) fun s ↦ ?_, ⟨max Cu Cv + δ * B, fun z ↦ ?_⟩, ⟨Cl, fun y ↦ ?_⟩, fun x hx ↦ ?_⟩,
    fun y ↦ (key y).1⟩
  · rw [hder]; exact h0 _
  · rw [hder]; exact h1 _
  · rw [hder2]; exact div_nonneg (h2 _) hδ.le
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
  sorry

theorem IsLocallyBoundedOn.le_envelope (hb : IsLocallyBoundedOn X K φ) {v : Cn m → ℝ}
    (hv : v ∈ smoothClass K φ) {y : Cn m} (hy : y ∈ X) : v y ≤ envelope K φ y := by
  sorry

/-- The envelope is above the functions of logarithmic growth that are smaller than `φ` on `K`. -/
theorem IsLocallyBoundedOn.le_envelope_of_lt (hb : IsLocallyBoundedOn X K φ) (hK : IsCompact K)
    (hφ : Continuous φ) {u : Cn m → ℝ} (hu : IsSmoothPsh u) (hug : HasLogGrowth 1 u)
    (huK : ∀ x ∈ K, u x < φ x) {y : Cn m} (hy : y ∈ X) : u y ≤ envelope K φ y := by
  sorry

theorem IsLocallyBoundedOn.envelope_le_envelopeReg (hb : IsLocallyBoundedOn X K φ)
    (hK : IsCompact K) (hφ : Continuous φ) {y : Cn m} (hy : y ∈ X) :
    envelope K φ y ≤ envelopeReg X K φ y := by
  sorry

/-- The envelope is lower semicontinuous on `X`. -/
theorem IsLocallyBoundedOn.lowerSemicontinuousOn_envelope (hb : IsLocallyBoundedOn X K φ)
    (hK : IsCompact K) (hφ : Continuous φ) : LowerSemicontinuousOn (envelope K φ) X := by
  sorry

theorem IsLocallyBoundedOn.aestronglyMeasurable_envelope (hb : IsLocallyBoundedOn X K φ)
    (hXc : IsClosed X) (hK : IsCompact K) (hφ : Continuous φ) {ρ : Measure (Cn m)}
    (hρ : ρ Xᶜ = 0) : AEStronglyMeasurable (envelope K φ) ρ := by
  sorry

/-- The envelope has logarithmic growth on the good part. -/
theorem IsCover.exists_envelope_le (hX : IsCover X π D d) (hK : IsCompact K) (hφ : Continuous φ)
    (hb : IsLocallyBoundedOn X K φ) :
    ∃ C : ℝ, ∀ y ∈ goodPart X π D, envelope K φ y ≤ logWeight y + C := by
  sorry

/-- An increasing sequence in the class that converges to the envelope almost everywhere. -/
theorem IsCover.exists_monotone_tendsto (hX : IsCover X π D d) {lam : Measure (Cn m)}
    (hl : IsLift X π D d lam) (hK : IsCompact K) (hφ : Continuous φ)
    (hb : IsLocallyBoundedOn X K φ) :
    ∃ v : ℕ → Cn m → ℝ, (∀ j, v j ∈ smoothClass K φ) ∧ (∀ y, Monotone fun j ↦ v j y) ∧
      ∀ᵐ y ∂lam, Tendsto (fun j ↦ v j y) atTop (𝓝 (envelope K φ y)) := by
  sorry

/-- In a regular chart the regularized envelope is equal to the envelope almost everywhere. -/
theorem IsHolChart.ae_envelopeReg_eq (hK : IsCompact K) (hφ : Continuous φ)
    (hb : IsLocallyBoundedOn X K φ) {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n}
    (hF : IsHolChart X W F h) :
    ∀ᵐ w ∂volume.restrict W, envelopeReg X K φ (F w) = envelope K φ (F w) := by
  sorry

/-- In a regular chart the regularized envelope is, on a small ball around each point, the limit of
a decreasing sequence of smooth plurisubharmonic functions. -/
theorem IsHolChart.exists_antitone_tendsto (hK : IsCompact K) (hφ : Continuous φ)
    (hb : IsLocallyBoundedOn X K φ) {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n}
    (hF : IsHolChart X W F h) {w₀ : Cn n} (hw₀ : w₀ ∈ W) :
    ∃ (r : ℝ) (w : ℕ → Cn n → ℝ) (B : ℝ), 0 < r ∧ ball w₀ r ⊆ W ∧
      (∀ j, IsSmoothPshOn (w j) (ball w₀ r)) ∧ (∀ z ∈ ball w₀ r, Antitone fun j ↦ w j z) ∧
      (∀ j, ∀ z ∈ ball w₀ r, w j z ≤ B) ∧
      ∀ z ∈ ball w₀ r, Tendsto (fun j ↦ w j z) atTop (𝓝 (envelopeReg X K φ (F z))) := by
  sorry

end Pluripotential
