/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.ConvexBody
public import Pluripotential.Equilibrium
public import RealSampling.Convex.Domain
public import RealSampling.Convex.KernelBounds
public import RealSampling.Equilibrium
public import RealSampling.Extremal.Proposition7

/-!
# The theorem of Berman, Boucksom and Witt Nyström on convex domains

For a smoothly bounded convex domain `Ω` of `ℝⁿ` the hypothesis `BermanBoucksomWittNystrom` of the
main theorems is a theorem (`IsSmoothConvexDomain.bermanBoucksomWittNystrom`). More generally it
holds for the weight `0` and a measure on `ℝⁿ` whose support is a compact set with interior points
and with a continuous extremal function (`bermanBoucksomWittNystrom_univ`).

The convergence of the Bergman measures is `Pluripotential.tendsto_bergman`, which is stated with
the envelope of the polynomials on `ℂⁿ`. The envelope belongs to the Lelong class, and by Siciak's
theorem it is the largest function of the class that is nonpositive on the set, so it is the
extremal function of the paper (`extremalReg_eq_polyEnvelope`). The equilibrium measure is read in
the chart `id` of the complexification `ℂⁿ` of `ℝⁿ`, and the kernel on the diagonal is the Bergman
function of the image of the measure in `ℂⁿ`. See `blueprint/M17_ConvexEquilibrium.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace RealSampling

variable {n : ℕ} {L : Set (Rn n)}

/-- The inclusion of `ℝⁿ`, as the set of all its points, in `ℂⁿ`. -/
@[expose] def toCnVal (x : (univ : Set (Rn n))) : Cn n := toCn (x : Rn n)

/-- The complexification of `ℝⁿ` is `ℂⁿ`. -/
theorem complexification_univ : complexification (univ : Set (Rn n)) = univ := by
  sorry

/-- The support of Lebesgue measure on a smoothly bounded convex domain is the closure of the
domain. -/
theorem IsSmoothConvexDomain.support_domainMeasure {Ω : Set (Rn n)} (hΩ : IsSmoothConvexDomain Ω) :
    (domainMeasure Ω).support = Subtype.val ⁻¹' closure Ω := by
  sorry

/-- A continuous envelope of the polynomials that are bounded by `1` on a set with interior points
belongs to the Lelong class. -/
theorem isLelong_polyEnvelope (hi : (interior L).Nonempty)
    (hV : Continuous (Pluripotential.polyEnvelope (toCn '' L) fun _ ↦ 0)) :
    IsLelong (Pluripotential.polyEnvelope (toCn '' L) fun _ ↦ 0) := by
  sorry

/-- **Siciak**: the extremal function of the Lelong class is the envelope of the polynomials. -/
theorem extremal_eq_polyEnvelope (hL : IsCompact L) (hi : (interior L).Nonempty)
    (hV : Continuous (Pluripotential.polyEnvelope (toCn '' L) fun _ ↦ 0)) :
    extremal (M := univ) (Subtype.val ⁻¹' L) (fun _ ↦ 0) =
      Pluripotential.polyEnvelope (toCn '' L) fun _ ↦ 0 := by
  sorry

/-- The regularized extremal function is the envelope of the polynomials, if this is continuous. -/
theorem extremalReg_eq_polyEnvelope (hL : IsCompact L) (hi : (interior L).Nonempty)
    (hV : Continuous (Pluripotential.polyEnvelope (toCn '' L) fun _ ↦ 0)) :
    extremalReg (M := univ) (Subtype.val ⁻¹' L) (fun _ ↦ 0) =
      Pluripotential.polyEnvelope (toCn '' L) fun _ ↦ 0 := by
  sorry

/-- The image in `ℂⁿ` of the normalized equilibrium measure is a multiple of the Monge–Ampère
measure of the envelope. -/
theorem IsEquilibriumMeasure.isMongeAmpereLimit (hL : IsCompact L) (hi : (interior L).Nonempty)
    (hV : Continuous (Pluripotential.polyEnvelope (toCn '' L) fun _ ↦ 0))
    {ν : Measure (univ : Set (Rn n))}
    (hν : IsEquilibriumMeasure n univ (Subtype.val ⁻¹' L) (fun _ ↦ 0) ν) :
    Pluripotential.IsMongeAmpereLimit (Pluripotential.polyEnvelope (toCn '' L) fun _ ↦ 0)
      ((ν univ)⁻¹.toReal * (n.factorial / Real.pi ^ n))
      (((ν univ)⁻¹ • ν).map toCnVal) := by
  sorry

variable {μ : Measure (univ : Set (Rn n))}

/-- The image in `ℂⁿ` of a weighted measure on `ℝⁿ` with weight `0` is admissible. -/
theorem IsWeightedMeasure.isAdmissible_map (hμ : IsWeightedMeasure univ μ fun _ ↦ 0) (k : ℕ) :
    Pluripotential.IsAdmissible (μ.map toCnVal) (fun _ ↦ 0) k := by
  sorry

variable {K : ℕ → ↥(univ : Set (Rn n)) → ↥(univ : Set (Rn n)) → ℝ}

/-- The Bernstein–Markov property for the image of the measure in `ℂⁿ`. -/
theorem BernsteinMarkov.hasBernsteinMarkov_map (hBM : BernsteinMarkov μ (fun _ ↦ 0) K)
    (hμ : IsWeightedMeasure univ μ fun _ ↦ 0) (hK : IsPolyKernel univ μ (fun _ ↦ 0) K)
    (hs : μ.support = Subtype.val ⁻¹' L) :
    Pluripotential.HasBernsteinMarkov (μ.map toCnVal) (toCn '' L) fun _ ↦ 0 := by
  sorry

/-- The reproducing kernel on the diagonal is the Bergman function of the image of the measure in
`ℂⁿ`. -/
theorem IsPolyKernel.diag_eq_bergmanFun (hK : IsPolyKernel univ μ (fun _ ↦ 0) K)
    (hμ : IsWeightedMeasure univ μ fun _ ↦ 0) {k : ℕ}
    {e : Pluripotential.Idx n k → MvPolynomial (Fin n) ℂ}
    (he : Pluripotential.IsPolyONB (μ.map toCnVal) (fun _ ↦ 0) k e)
    (x : (univ : Set (Rn n))) :
    K k x x = Pluripotential.bergmanFun (fun _ ↦ 0) k e (toCnVal x) := by
  sorry

/-- **Theorem of Berman, Boucksom and Witt Nyström** on `ℝⁿ` for the weight `0` and a measure whose
support is a compact set with interior points and with a continuous extremal function. -/
theorem bermanBoucksomWittNystrom_univ (hL : IsCompact L) (hi : (interior L).Nonempty)
    (hV : Continuous (Pluripotential.polyEnvelope (toCn '' L) fun _ ↦ 0))
    (hs : μ.support = Subtype.val ⁻¹' L) :
    BermanBoucksomWittNystrom n univ μ (fun _ ↦ 0) K := by
  sorry

/-- **Theorem of Berman, Boucksom and Witt Nyström** for Lebesgue measure on a smoothly bounded
convex domain. -/
theorem IsSmoothConvexDomain.bermanBoucksomWittNystrom {Ω : Set (Rn n)}
    (hΩ : IsSmoothConvexDomain Ω) :
    BermanBoucksomWittNystrom n univ (domainMeasure Ω) (fun _ ↦ 0) K := by
  sorry

end RealSampling
