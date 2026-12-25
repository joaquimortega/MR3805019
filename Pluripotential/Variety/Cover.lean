/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Local

/-!
# Measures and sections on a branched covering

The lift of Lebesgue measure, the Monge–Ampère density in the sheets, the exhaustion function, and
charts. See `blueprint/M18_Varieties.md`, sections 1.5, 1.6 and 2.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {m n : ℕ}

variable {X : Set (Cn m)} {π : Cn m →L[ℂ] Cn n} {D : MvPolynomial (Fin n) ℂ} {d : ℕ}

/-- The lift of Lebesgue measure exists. -/
theorem IsCover.exists_isLift (hX : IsCover X π D d) : ∃ lam, IsLift X π D d lam := by
  sorry

/-- The sheets are regular charts. -/
theorem IsSheets.isHolChart (hX : IsClosed X) {z : Cn n} {r : ℝ} {σ : Fin d → Cn n → Cn m}
    (h : IsSheets X π D z r σ) (i : Fin d) : IsHolChart X (ball z r) (σ i) π := by
  sorry

/-- The density in a sheet. -/
theorem IsSheets.liftDensity_eq (hX : IsClosed X) {z : Cn n} {r : ℝ} {σ : Fin d → Cn n → Cn m}
    (h : IsSheets X π D z r σ) (u : Cn m → ℝ) (i : Fin d) {w : Cn n} (hw : w ∈ ball z r) :
    liftDensity X π u (σ i w) = maDensity (fun x ↦ u (σ i x)) w := by
  sorry

theorem IsCover.liftDensity_nonneg (hX : IsCover X π D d) {u : Cn m → ℝ} (hu : IsSmoothPsh u)
    {y : Cn m} (hy : y ∈ goodPart X π D) : 0 ≤ liftDensity X π u y := by
  sorry

theorem IsCover.continuousOn_liftDensity (hX : IsCover X π D d) {u : Cn m → ℝ}
    (hu : ContDiff ℝ ∞ u) : ContinuousOn (liftDensity X π u) (goodPart X π D) := by
  sorry

theorem IsCover.measurableSet_goodPart (hX : IsCover X π D d) :
    MeasurableSet (goodPart X π D) := by
  sorry

theorem IsCover.exists_le_exhaustion (hX : IsCover X π D d) :
    ∃ C : ℝ, ∀ y ∈ goodPart X π D, logWeight y - C ≤ exhaustion π D y := by
  sorry

theorem IsCover.isCompact_exhaustion_le (hX : IsCover X π D d) (A : ℝ) :
    IsCompact {y | y ∈ goodPart X π D ∧ exhaustion π D y ≤ A} := by
  sorry

/-- A null set of the lift is a null set in every regular chart. -/
theorem IsLift.ae_comp_chart {lam : Measure (Cn m)} (hl : IsLift X π D d lam)
    (hX : IsCover X π D d) {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n}
    (hF : IsHolChart X W F h) {P : Cn m → Prop} (hP : ∀ᵐ y ∂lam, P y) :
    ∀ᵐ w ∂volume.restrict W, P (F w) := by
  sorry

/-- The Monge–Ampère mass in a regular chart is at most the mass on the good part of the image. -/
theorem IsLift.setLIntegral_maDensity_comp_le {lam : Measure (Cn m)} (hl : IsLift X π D d lam)
    (hX : IsCover X π D d) {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n}
    (hF : IsHolChart X W F h) {u : Cn m → ℝ} (hu : IsSmoothPsh u) {g : Cn m → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ w in W, g (F w) * ENNReal.ofReal (maDensity (fun x ↦ u (F x)) w) ≤
      ∫⁻ y, g y * ENNReal.ofReal (liftDensity X π u y) ∂lam := by
  sorry

end Pluripotential
