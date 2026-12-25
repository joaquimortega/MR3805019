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

/-- The class is directed. -/
theorem exists_max_le_smoothClass (hK : IsCompact K) (hφ : Continuous φ) {u v : Cn m → ℝ}
    (hu : u ∈ smoothClass K φ) (hv : v ∈ smoothClass K φ) :
    ∃ w ∈ smoothClass K φ, ∀ y, max (u y) (v y) ≤ w y := by
  sorry

theorem envelope_le_of_mem (hK : IsCompact K) (hφ : Continuous φ) {x : Cn m} (hx : x ∈ K) :
    envelope K φ x ≤ φ x := by
  sorry

theorem IsLocallyBoundedOn.le_envelope (hb : IsLocallyBoundedOn X K φ) {v : Cn m → ℝ}
    (hv : v ∈ smoothClass K φ) {y : Cn m} (hy : y ∈ X) : v y ≤ envelope K φ y := by
  sorry

/-- The envelope is lower semicontinuous on `X`. -/
theorem IsLocallyBoundedOn.lowerSemicontinuousOn_envelope (hb : IsLocallyBoundedOn X K φ)
    (hK : IsCompact K) (hφ : Continuous φ) : LowerSemicontinuousOn (envelope K φ) X := by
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
