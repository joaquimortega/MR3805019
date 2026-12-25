/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Defs

/-!
# The equilibrium measure

Statement-level definitions of Section 2.2 of the paper: the complexification `X` of `M`, the Lelong
class, the extremal function, the Monge–Ampère measure and the equilibrium measure; and the
statement (1.8) of the theorem of Berman, Boucksom and Witt Nyström, which is proved in
`RealSampling/Variety/Convergence.lean`.

## Conventions

* Weights are normalized as in the paper: `|p|² e^{-kφ}`, and the Lelong class has the growth
  `log (1 + ‖z‖²)`. The Monge–Ampère measure of a smooth function `u` on `ℂⁿ` is
  `(n! / πⁿ) det (∂²u / ∂zᵢ∂z̄ⱼ)` times Lebesgue measure; the factor plays no role, because the
  equilibrium measure is always divided by its mass.
* The functions of the Lelong class are bounded below here. This does not change the envelope: one
  can replace `u` by `max u b`, where `b` is a lower bound of the weight on the compact set.
* The Monge–Ampère measure of a locally bounded plurisubharmonic function is defined by the
  theorem of Bedford and Taylor: it is the limit of the measures of every decreasing sequence of
  smooth plurisubharmonic functions with limit `u`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ}

/-- The inclusion of `ℝᵐ` in `ℂᵐ`. -/
def toCn (x : Rn m) : Cn m := WithLp.toLp 2 fun i ↦ (x i : ℂ)

/-- The complexification `X` of `M`: the common zeros in `ℂᵐ` of the polynomials that vanish on
`M`. -/
def complexification (M : Set (Rn m)) : Set (Cn m) :=
  {z | ∀ p ∈ idealOf M, MvPolynomial.aeval (fun i ↦ z i) p = 0}

/-- The Lelong class: plurisubharmonic functions on `ℂᵐ` of logarithmic growth (bounded below). -/
structure IsLelong (u : Cn m → ℝ) : Prop where
  upperSemicontinuous : UpperSemicontinuous u
  submean : ∀ z w : Cn m,
    u z ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, u (z + Complex.exp (θ * Complex.I) • w)
  bddBelow : BddBelow (range u)
  growth : ∃ C : ℝ, ∀ z, u z ≤ Real.log (1 + ‖z‖ ^ 2) + C

/-- The functions of the Lelong class that are at most `φ` on the subset `K` of `M`. -/
def lelongBelow {M : Set (Rn m)} (K : Set M) (φ : M → ℝ) : Set (Cn m → ℝ) :=
  {u | IsLelong u ∧ ∀ x ∈ K, u (toCn x) ≤ φ x}

/-- The Siciak extremal function `v_{K,φ}`. -/
def extremal {M : Set (Rn m)} (K : Set M) (φ : M → ℝ) (z : Cn m) : ℝ :=
  sSup ((fun u ↦ u z) '' lelongBelow K φ)

/-- The upper semicontinuous regularization of `v_{K,φ}` on the complexification of `M`. -/
def extremalReg {M : Set (Rn m)} (K : Set M) (φ : M → ℝ) (z : Cn m) : ℝ :=
  limsup (extremal K φ) (𝓝[complexification M] z)

/-- The complex Hessian `∂²u / ∂zᵢ∂z̄ⱼ`. -/
def complexHessian (u : Cn n → ℝ) (z : Cn n) : Matrix (Fin n) (Fin n) ℂ := fun i j ↦
  let D (v w : Cn n) : ℂ := (fderiv ℝ (fderiv ℝ u) z v w : ℝ)
  let e (i : Fin n) : Cn n := EuclideanSpace.single i 1
  (D (e i) (e j) + D (Complex.I • e i) (Complex.I • e j) +
    Complex.I * (D (e i) (Complex.I • e j) - D (Complex.I • e i) (e j))) / 4

/-- The density `(n! / πⁿ) det (∂²u / ∂zᵢ∂z̄ⱼ)` of the Monge–Ampère measure of a smooth function. -/
def mongeAmpereDensity (u : Cn n → ℝ) (z : Cn n) : ℝ :=
  n.factorial / Real.pi ^ n * (complexHessian u z).det.re

/-- The functional `I` on the test functions of the open set `Ω ⊆ ℂⁿ` is the Monge–Ampère measure of
the locally bounded plurisubharmonic function `u`: it is the limit of the Monge–Ampère measures of
all the decreasing sequences of smooth plurisubharmonic functions with limit `u`. -/
def IsMongeAmpere (Ω : Set (Cn n)) (u : Cn n → ℝ) (I : (Cn n → ℝ) → ℝ) : Prop :=
  ∀ (Ω' : Set (Cn n)) (w : ℕ → Cn n → ℝ), IsOpen Ω' → Ω' ⊆ Ω →
    (∀ j, ContDiffOn ℝ ∞ (w j) Ω' ∧ ∀ z ∈ Ω', (complexHessian (w j) z).PosSemidef) →
    (∀ z ∈ Ω', Antitone fun j ↦ w j z) →
    (∀ z ∈ Ω', Tendsto (fun j ↦ w j z) atTop (𝓝 (u z))) →
    ∀ f : Cn n → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ Ω' →
      Tendsto (fun j ↦ ∫ z, f z * mongeAmpereDensity (w j) z) atTop (𝓝 (I f))

/-- `F`, with inverse `h`, is a holomorphic parametrization by the open set `W ⊆ ℂⁿ` of an open
part of the regular set of `X ⊆ ℂᵐ`. -/
structure IsRegularChart (X : Set (Cn m)) (W : Set (Cn n)) (F : Cn n → Cn m) (h : Cn m → Cn n) :
    Prop where
  isOpen : IsOpen W
  differentiableOn : DifferentiableOn ℂ F W
  injective_fderiv : ∀ w ∈ W, Function.Injective (fderiv ℂ F w)
  exists_isOpen : ∃ U : Set (Cn m), IsOpen U ∧ F '' W = X ∩ U
  continuousOn : ContinuousOn h (F '' W)
  leftInvOn : ∀ w ∈ W, h (F w) = w

/-- `ν` is the equilibrium measure of the weighted set `(K, φ)`, `K ⊆ M`: the Monge–Ampère measure
`(dd^c v^*)ⁿ` of the regularized extremal function on the regular part of the `n`-dimensional
variety `X`, without mass on the singular part. The set `K` is not pluripolar in `X`: the functions
of the envelope are locally uniformly bounded on `X`.

These conditions determine `ν` (`IsEquilibriumMeasure.unique`): near each point a plurisubharmonic
function is the decreasing limit of its convolutions, so `isMongeAmpere` fixes `ν` on the regular
part, and `singular` fixes the rest. The existence of `ν` is the theorem of Bedford and Taylor. It
is proved for the compact smooth `M` of Theorems 2 and 5 (`existsUnique_isEquilibriumMeasure`), and
in `exists_isEquilibriumMeasure` if `locallyBounded` holds, `X` has a regular chart of dimension
`n`, and there is a weighted measure with the Bernstein–Markov property. -/
structure IsEquilibriumMeasure (n : ℕ) (M : Set (Rn m)) (K : Set M) (φ : M → ℝ) (ν : Measure M) :
    Prop where
  isFiniteMeasure : IsFiniteMeasure ν
  ne_zero : ν ≠ 0
  locallyBounded : ∀ z ∈ complexification M, ∃ U ∈ 𝓝 z, ∃ B : ℝ,
    ∀ w ∈ U ∩ complexification M, ∀ u ∈ lelongBelow K φ, u w ≤ B
  isMongeAmpere : ∀ (W : Set (Cn n)) (F : Cn n → Cn m) (h : Cn m → Cn n),
    IsRegularChart (complexification M) W F h →
      IsMongeAmpere W (extremalReg K φ ∘ F)
        fun f ↦ ∫ x in {x : M | toCn x ∈ F '' W}, f (h (toCn x)) ∂ν
  singular : ν {x : M | ¬ ∃ (W : Set (Cn n)) (F : Cn n → Cn m) (h : Cn m → Cn n),
    IsRegularChart (complexification M) W F h ∧ toCn x ∈ F '' W} = 0

/-- The convergence (1.8), `N_k⁻¹ B_k μ → μ_eq` in the weak topology, for a probability measure
`μeq`. -/
def BergmanConvergence (M : Set (Rn m)) (μ : Measure M) (φ : M → ℝ) (K : ℕ → M → M → ℝ)
    (μeq : Measure M) : Prop :=
  ∀ f : M → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun k ↦ (dimPoly M k : ℝ)⁻¹ * ∫ x, f x * K k x x ∂weightedMeasure μ φ k) atTop
      (𝓝 (∫ x, f x ∂μeq))

/-- **Theorem of Berman, Boucksom and Witt Nyström** (Acta Math. 207 (2011), 1–27), for the
weighted measure `(μ, φ)` on the `n`-dimensional variety `M`: under the Bernstein–Markov property,
the normalized Bergman measures `N_k⁻¹ B_k μ` converge to the normalized equilibrium measure. This
is only the statement; it is proved for all `M`, `μ` and `φ` in `bermanBoucksomWittNystrom`. In the
reference the ambient space is a compact complex manifold; the paper uses the theorem, as here, on
the projective closure of `X`, which may be singular or reducible. -/
def BermanBoucksomWittNystrom (n : ℕ) (M : Set (Rn m)) (μ : Measure M) (φ : M → ℝ)
    (K : ℕ → M → M → ℝ) : Prop :=
  HasAlgebraicDimLE n M → IsWeightedMeasure M μ φ → IsPolyKernel M μ φ K → BernsteinMarkov μ φ K →
    ∀ ν, IsEquilibriumMeasure n M μ.support φ ν → BergmanConvergence M μ φ K ((ν univ)⁻¹ • ν)

end RealSampling
