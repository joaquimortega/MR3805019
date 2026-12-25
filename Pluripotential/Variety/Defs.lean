/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Defs

/-!
# Affine varieties as branched coverings of `ℂⁿ`

Definitions for the convergence of Bergman measures on an affine variety `X ⊆ ℂᵐ` of dimension `n`,
which may be singular or reducible. See `blueprint/M18_Varieties.md`.

* `zariskiHull S` is the smallest algebraic set that contains `S`; `polySpaceOn X k` is the space of
  the restrictions to `X` of the polynomials of degree at most `k`, `polyDim X k` its dimension.
* `IsCover X π D d`: the linear map `π : ℂᵐ → ℂⁿ` is a covering with `d` sheets of the part
  `goodPart X π D` of `X` where the polynomial `D ∘ π` does not vanish, and the dimensions of the
  spaces of polynomials are those that correspond to `d` sheets.
* `exhaustion π D` tends to infinity at the ends of `goodPart X π D`.
* `IsLift X π D lam`: `lam` is the lift to `goodPart X π D` of Lebesgue measure on `ℂⁿ`.
* `liftDensity X π u` is the density of the Monge–Ampère measure of `u` on `goodPart X π D` with
  respect to that lift.
* `envelope K φ` is the supremum of the class `smoothClass K φ` of the smooth plurisubharmonic
  functions on `ℂᵐ` of logarithmic growth that are smaller than `φ` on `K`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

@[expose] public noncomputable section

namespace Pluripotential

variable {m n : ℕ}

/-- `u` is smooth and plurisubharmonic on the open set `Ω`. -/
structure IsSmoothPshOn (u : Cn n → ℝ) (Ω : Set (Cn n)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ u Ω
  posSemidef : ∀ z ∈ Ω, (complexHessian u z).PosSemidef

/-! ## Polynomials on a set -/

/-- The smallest algebraic subset of `ℂᵐ` that contains `S`. -/
def zariskiHull (S : Set (Cn m)) : Set (Cn m) :=
  {z | ∀ p : MvPolynomial (Fin m) ℂ, (∀ y ∈ S, polyEval p y = 0) → polyEval p z = 0}

/-- The restriction of a polynomial to a set, as a linear map. -/
def evalOn (X : Set (Cn m)) : MvPolynomial (Fin m) ℂ →ₗ[ℂ] (X → ℂ) where
  toFun p y := polyEval p y
  map_add' p q := by ext y; simp [polyEval]
  map_smul' c p := by ext y; simp [polyEval]

/-- The space of the restrictions to `X` of the polynomials of degree at most `k`. -/
def polySpaceOn (X : Set (Cn m)) (k : ℕ) : Submodule ℂ (X → ℂ) :=
  (MvPolynomial.restrictTotalDegree (Fin m) ℂ k).map (evalOn X)

/-- The dimension of `polySpaceOn X k`. -/
def polyDim (X : Set (Cn m)) (k : ℕ) : ℕ := Module.finrank ℂ (polySpaceOn X k)

/-- The products of the functions of `polySpaceOn X l` with `(D ∘ π) ^ j`. -/
def multiples (X : Set (Cn m)) (π : Cn m →L[ℂ] Cn n) (D : MvPolynomial (Fin n) ℂ) (j l : ℕ) :
    Submodule ℂ (X → ℂ) :=
  (polySpaceOn X l).map (LinearMap.mulLeft ℂ fun y : X ↦ polyEval D (π y) ^ j)

/-! ## Charts and coverings -/

/-- `F`, with inverse `h`, is a holomorphic parametrization by the open set `W ⊆ ℂⁿ` of an open part
of the regular set of `X ⊆ ℂᵐ`. -/
structure IsHolChart (X : Set (Cn m)) (W : Set (Cn n)) (F : Cn n → Cn m) (h : Cn m → Cn n) :
    Prop where
  isOpen : IsOpen W
  differentiableOn : DifferentiableOn ℂ F W
  injective_fderiv : ∀ w ∈ W, Function.Injective (fderiv ℂ F w)
  exists_isOpen : ∃ U : Set (Cn m), IsOpen U ∧ F '' W = X ∩ U
  continuousOn : ContinuousOn h (F '' W)
  leftInvOn : ∀ w ∈ W, h (F w) = w

/-- The values of a chart are in `X`. -/
theorem IsHolChart.mem {X : Set (Cn m)} {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n}
    (hF : IsHolChart X W F h) {w : Cn n} (hw : w ∈ W) : F w ∈ X := by
  obtain ⟨U, -, hU⟩ := hF.exists_isOpen
  exact (hU.subset (mem_image_of_mem F hw)).1

/-- The part of `X` where `D ∘ π` does not vanish. -/
def goodPart (X : Set (Cn m)) (π : Cn m →L[ℂ] Cn n) (D : MvPolynomial (Fin n) ℂ) : Set (Cn m) :=
  {y | y ∈ X ∧ polyEval D (π y) ≠ 0}

/-- The maps `σ i` are holomorphic sections of `π` on the ball `B(z, r)`, where `D` does not vanish;
their values are different, and they give all the points of `X` over the ball. -/
structure IsSheets (X : Set (Cn m)) (π : Cn m →L[ℂ] Cn n) (D : MvPolynomial (Fin n) ℂ) {d : ℕ}
    (z : Cn n) (r : ℝ) (σ : Fin d → Cn n → Cn m) : Prop where
  pos : 0 < r
  ne_zero : ∀ w ∈ ball z r, polyEval D w ≠ 0
  differentiableOn : ∀ i, DifferentiableOn ℂ (σ i) (ball z r)
  mem : ∀ i, ∀ w ∈ ball z r, σ i w ∈ X
  proj : ∀ i, ∀ w ∈ ball z r, π (σ i w) = w
  injective : ∀ w ∈ ball z r, Function.Injective fun i ↦ σ i w
  surjective : ∀ y ∈ X, π y ∈ ball z r → ∃ i, σ i (π y) = y

/-- `π` is a covering with `d` sheets of the part of the closed set `X` where `D ∘ π` does not
vanish; at infinity `y` is controlled by `π y`; the spaces of polynomials on `X` have the dimensions
that correspond to `d` sheets, with an error of lower order; and the zeros of `D ∘ π` are a null set
in the regular charts of `X`. -/
structure IsCover (X : Set (Cn m)) (π : Cn m →L[ℂ] Cn n) (D : MvPolynomial (Fin n) ℂ) (d : ℕ) :
    Prop where
  isClosed : IsClosed X
  ne_zero : D ≠ 0
  one_le : 1 ≤ d
  exists_isSheets : ∀ z, polyEval D z ≠ 0 →
    ∃ (r : ℝ) (σ : Fin d → Cn n → Cn m), IsSheets X π D z r σ
  exists_norm_le : ∃ C : ℝ, ∀ y ∈ X, ‖y‖ ≤ C * (1 + ‖π y‖)
  multiples_le : ∀ j k : ℕ, j * (D.totalDegree + 1) ≤ k →
    multiples X π D j (k - j * (D.totalDegree + 1)) ≤ polySpaceOn X k
  abs_polyDim_sub_le : ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
    |(polyDim X k : ℝ) - d * (k : ℝ) ^ n / n.factorial| ≤ C * (k : ℝ) ^ n / k
  polyDim_le_add : ∃ C : ℝ, ∀ j k : ℕ, 1 ≤ k → j * (D.totalDegree + 1) ≤ k →
    (polyDim X k : ℝ) ≤ Module.finrank ℂ (multiples X π D j (k - j * (D.totalDegree + 1))) +
      C * (j + 1) * (k : ℝ) ^ n / k
  volume_eq_zero : ∀ (W : Set (Cn n)) (F : Cn n → Cn m) (h : Cn m → Cn n), IsHolChart X W F h →
    volume {w | w ∈ W ∧ polyEval D (π (F w)) = 0} = 0

/-- A function that tends to infinity at the ends of `goodPart X π D`. -/
def exhaustion (π : Cn m →L[ℂ] Cn n) (D : MvPolynomial (Fin n) ℂ) (y : Cn m) : ℝ :=
  (D.totalDegree + 1) * logWeight y - Real.log (‖polyEval D (π y)‖ ^ 2)

/-- `lam` is the lift to `goodPart X π D` of Lebesgue measure on `ℂⁿ`: over a ball with sections it
is the sum of the images of Lebesgue measure by the sections. -/
structure IsLift (X : Set (Cn m)) (π : Cn m →L[ℂ] Cn n) (D : MvPolynomial (Fin n) ℂ) (d : ℕ)
    (lam : Measure (Cn m)) : Prop where
  compl_eq_zero : lam (goodPart X π D)ᶜ = 0
  setLIntegral_eq : ∀ (z : Cn n) (r : ℝ) (σ : Fin d → Cn n → Cn m), IsSheets X π D z r σ →
    ∀ f : Cn m → ℝ≥0∞, Measurable f →
      ∫⁻ y in π ⁻¹' ball z r, f y ∂lam = ∫⁻ w in ball z r, ∑ i, f (σ i w)

open Classical in
/-- A holomorphic section of `π` near `π y`, with values in `X`, that passes through `y`; the
constant function if there is none. -/
def localSection (X : Set (Cn m)) (π : Cn m →L[ℂ] Cn n) (y : Cn m) : Cn n → Cn m :=
  if h : ∃ σ : Cn n → Cn m, σ (π y) = y ∧
      ∃ r > 0, DifferentiableOn ℂ σ (ball (π y) r) ∧ ∀ w ∈ ball (π y) r, σ w ∈ X ∧ π (σ w) = w
  then h.choose else fun _ ↦ y

/-- The density at `y` of the Monge–Ampère measure of the restriction of `u` to `X`, in the
coordinates given by `π`. -/
def liftDensity (X : Set (Cn m)) (π : Cn m →L[ℂ] Cn n) (u : Cn m → ℝ) (y : Cn m) : ℝ :=
  maDensity (fun w ↦ u (localSection X π y w)) (π y)

/-! ## Measures and orthonormal bases on `X` -/

/-- `μ` is a finite measure on the compact subset `K` of `X`, and a polynomial that vanishes
almost everywhere for `μ` vanishes on `X`. -/
structure IsNondegenerateOn (X K : Set (Cn m)) (μ : Measure (Cn m)) : Prop where
  isFiniteMeasure : IsFiniteMeasure μ
  isCompact : IsCompact K
  subset : K ⊆ X
  compl_eq_zero : μ Kᶜ = 0
  eq_zero : ∀ p : MvPolynomial (Fin m) ℂ, (∀ᵐ y ∂μ, polyEval p y = 0) → ∀ y ∈ X, polyEval p y = 0

/-- The polynomials `e i` are an orthonormal basis of `polySpaceOn X k` in `L²(e^{-kψ} ρ)`; their
number is the dimension of that space. -/
structure IsONBOn (X : Set (Cn m)) (ρ : Measure (Cn m)) (ψ : Cn m → ℝ) (k : ℕ)
    (e : Fin (polyDim X k) → MvPolynomial (Fin m) ℂ) : Prop where
  totalDegree_le : ∀ i, (e i).totalDegree ≤ k
  orthonormal : ∀ i j, polyInner ρ ψ k (e i) (e j) = if i = j then 1 else 0

/-- The Bergman function `∑ |eᵢ|² e^{-kψ}` of a finite family of polynomials. -/
def bergmanOn {ι : Type*} [Fintype ι] (ψ : Cn m → ℝ) (k : ℕ) (e : ι → MvPolynomial (Fin m) ℂ)
    (y : Cn m) : ℝ :=
  (∑ i, ‖polyEval (e i) y‖ ^ 2) * Real.exp (-(k * ψ y))

/-- The auxiliary measure: the lift `lam` with the density `(1 + ‖π y‖²)^{-(n+1)}`, plus `c μ`. -/
def refMeasure (π : Cn m →L[ℂ] Cn n) (lam μ : Measure (Cn m)) (c : ℝ) : Measure (Cn m) :=
  lam.withDensity (fun y ↦ ENNReal.ofReal (((1 + ‖π y‖ ^ 2) ^ (n + 1))⁻¹)) + ENNReal.ofReal c • μ

/-! ## The envelope -/

/-- The smooth plurisubharmonic functions on `ℂᵐ` that are smaller than `φ` on `K` and differ from
`logWeight` by a bounded function. -/
def smoothClass (K : Set (Cn m)) (φ : Cn m → ℝ) : Set (Cn m → ℝ) :=
  {v | IsSmoothPsh v ∧ HasLogGrowth 1 v ∧ (∃ C : ℝ, ∀ y, logWeight y - C ≤ v y) ∧
    ∀ x ∈ K, v x < φ x}

/-- The envelope of `φ` on `K`: the supremum of `smoothClass K φ`. -/
def envelope (K : Set (Cn m)) (φ : Cn m → ℝ) (y : Cn m) : ℝ :=
  sSup ((fun v ↦ v y) '' smoothClass K φ)

/-- The upper semicontinuous regularization of the envelope along `X`. -/
def envelopeReg (X K : Set (Cn m)) (φ : Cn m → ℝ) (y : Cn m) : ℝ :=
  limsup (envelope K φ) (𝓝[X] y)

/-- The functions of the envelope are locally uniformly bounded above on `X`. -/
def IsLocallyBoundedOn (X K : Set (Cn m)) (φ : Cn m → ℝ) : Prop :=
  ∀ y ∈ X, ∃ U ∈ 𝓝 y, ∃ B : ℝ, ∀ x ∈ U ∩ X, ∀ v ∈ smoothClass K φ, v x ≤ B

/-- The functional `I` on the test functions of the open set `Ω ⊆ ℂⁿ` is the Monge–Ampère measure of
`u`: the limit of the Monge–Ampère measures of all the decreasing sequences of smooth
plurisubharmonic functions with limit `u`. -/
def IsMongeAmpereOn (Ω : Set (Cn n)) (u : Cn n → ℝ) (I : (Cn n → ℝ) → ℝ) : Prop :=
  ∀ (Ω' : Set (Cn n)) (w : ℕ → Cn n → ℝ), IsOpen Ω' → Ω' ⊆ Ω → (∀ j, IsSmoothPshOn (w j) Ω') →
    (∀ z ∈ Ω', Antitone fun j ↦ w j z) → (∀ z ∈ Ω', Tendsto (fun j ↦ w j z) atTop (𝓝 (u z))) →
    ∀ f : Cn n → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ Ω' →
      Tendsto (fun j ↦ ∫ z, f z * maDensity (w j) z) atTop (𝓝 (I f))

/-- `ν` is a finite measure that is the Monge–Ampère measure of the regularized envelope in all the
regular charts of `X`, and has no mass outside them. -/
structure IsEquilibriumOn (n : ℕ) (X K : Set (Cn m)) (φ : Cn m → ℝ) (ν : Measure (Cn m)) :
    Prop where
  isFiniteMeasure : IsFiniteMeasure ν
  isMongeAmpere : ∀ (W : Set (Cn n)) (F : Cn n → Cn m) (h : Cn m → Cn n), IsHolChart X W F h →
    IsMongeAmpereOn W (envelopeReg X K φ ∘ F) fun f ↦ ∫ y in F '' W, f (h y) ∂ν
  singular : ν {y | ¬ ∃ (W : Set (Cn n)) (F : Cn n → Cn m) (h : Cn m → Cn n),
    IsHolChart X W F h ∧ y ∈ F '' W} = 0

end Pluripotential
