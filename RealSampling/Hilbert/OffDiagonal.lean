/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Hilbert.Kernel
public import RealSampling.Algebra.HilbertFunction

/-!
# The off-diagonal estimate of the reproducing kernel

Theorem 17 of Berman and Ortega-Cerdà, *Sampling of real multivariate polynomials and
pluripotential theory*: `k⁻ⁿ ∬ K_k(x, y)² |x - y|² ≤ C / k`. The double integral is expressed in
an orthonormal basis as a trace, which is bounded by the increment of `dim H_k`. The file also has
the facts on weighted measures and the estimate of the first marginal of the transport plans used
for Theorems 1 and 5. See `blueprint/M03_OffDiagonal.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

section Abstract

variable {X : Type*} [MeasurableSpace X] {V W : Submodule ℝ (X → ℝ)} {ν : Measure X}
  {K : X → X → ℝ}

/-- A product of two functions of `V` and a bounded function is integrable. -/
private theorem IsL2Space.integrable_bdd_mul (hV : IsL2Space V ν) {f g h : X → ℝ}
    (hf : AEStronglyMeasurable f ν) {B : ℝ} (hB : ∀ᵐ x ∂ν, |f x| ≤ B) (hg : g ∈ V)
    (hh : h ∈ V) : Integrable (fun x ↦ f x * (g x * h x)) ν :=
  (hV.integrable_mul hg hh).bdd_mul hf hB

/-- The inner integral of `|f(x) - f(y)|² K(x, y)²`, in an orthonormal basis. -/
private theorem IsKernel.integral_sub_sq_mul_sq_inner (hV : IsL2Space V ν) (hK : IsKernel V ν K)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → X → ℝ} (he : IsONB V ν e) {f : X → ℝ}
    (hf : AEStronglyMeasurable f ν) {B : ℝ} (hB : ∀ᵐ x ∂ν, |f x| ≤ B) (x : X) :
    Integrable (fun y ↦ (f x - f y) ^ 2 * K x y ^ 2) ν ∧
      ∫ y, (f x - f y) ^ 2 * K x y ^ 2 ∂ν = ∑ i, ∑ j,
        (f x ^ 2 * (e i x * e j x) * (if i = j then 1 else 0)
          - 2 * (f x * (e i x * e j x)) * (∫ y, f y * (e i y * e j y) ∂ν)
          + e i x * e j x * ∫ y, f y ^ 2 * (e i y * e j y) ∂ν) := by
  have hf2 : AEStronglyMeasurable (fun x ↦ f x ^ 2) ν := hf.pow 2
  have hB2 : ∀ᵐ x ∂ν, |f x ^ 2| ≤ B ^ 2 := by
    filter_upwards [hB] with x hx
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h0 : ∀ i j, Integrable (fun y ↦ e i y * e j y) ν :=
    fun i j ↦ hV.integrable_mul (he.mem i) (he.mem j)
  have h1 : ∀ i j, Integrable (fun y ↦ f y * (e i y * e j y)) ν :=
    fun i j ↦ hV.integrable_bdd_mul hf hB (he.mem i) (he.mem j)
  have h2 : ∀ i j, Integrable (fun y ↦ f y ^ 2 * (e i y * e j y)) ν :=
    fun i j ↦ hV.integrable_bdd_mul hf2 hB2 (he.mem i) (he.mem j)
  have hexp : (fun y ↦ (f x - f y) ^ 2 * K x y ^ 2) = fun y ↦ ∑ i, ∑ j,
      (f x ^ 2 * (e i x * e j x) * (e i y * e j y)
        - 2 * (f x * (e i x * e j x)) * (f y * (e i y * e j y))
        + e i x * e j x * (f y ^ 2 * (e i y * e j y))) := by
    funext y
    rw [hK.eq_sum he, sq (∑ i, e i x * e i y), Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hterm : ∀ i j, Integrable (fun y ↦
      f x ^ 2 * (e i x * e j x) * (e i y * e j y)
        - 2 * (f x * (e i x * e j x)) * (f y * (e i y * e j y))
        + e i x * e j x * (f y ^ 2 * (e i y * e j y))) ν := fun i j ↦
    (((h0 i j).const_mul _).sub ((h1 i j).const_mul _)).add ((h2 i j).const_mul _)
  rw [hexp]
  refine ⟨integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm i j, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hterm i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_add, integral_sub, integral_const_mul, integral_const_mul, integral_const_mul,
    he.integral_mul]
  · exact (h0 i j).const_mul _
  · exact (h1 i j).const_mul _
  · exact ((h0 i j).const_mul _).sub ((h1 i j).const_mul _)
  · exact (h2 i j).const_mul _

/-- The inner integral of `|f(x) - f(y)|² K(x, y)²` is integrable. -/
private theorem IsKernel.integrable_integral_sub_sq_mul_sq (hV : IsL2Space V ν)
    (hK : IsKernel V ν K) {f : X → ℝ} (hf : AEStronglyMeasurable f ν) {B : ℝ}
    (hB : ∀ᵐ x ∂ν, |f x| ≤ B) :
    Integrable (fun x ↦ ∫ y, (f x - f y) ^ 2 * K x y ^ 2 ∂ν) ν := by
  obtain ⟨e, he⟩ := hV.exists_isONB
  have hf2 : AEStronglyMeasurable (fun x ↦ f x ^ 2) ν := hf.pow 2
  have hB2 : ∀ᵐ x ∂ν, |f x ^ 2| ≤ B ^ 2 := by
    filter_upwards [hB] with x hx
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  simp only [fun x ↦ (hK.integral_sub_sq_mul_sq_inner hV he hf hB x).2]
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
  refine (Integrable.sub ?_ ?_).add ?_
  · exact (hV.integrable_bdd_mul hf2 hB2 (he.mem i) (he.mem j)).mul_const _
  · exact ((hV.integrable_bdd_mul hf hB (he.mem i) (he.mem j)).const_mul 2).mul_const _
  · exact (hV.integrable_mul (he.mem i) (he.mem j)).mul_const _

/-- The claim on p. 812, in terms of an orthonormal basis: `½ ∬ |f(x) - f(y)|² K(x, y)²` is the
trace of `T_{f²} - T_f²`, where `T_f` is the Toeplitz operator with symbol `f`. -/
theorem IsKernel.integral_sub_sq_mul_sq (hV : IsL2Space V ν) (hK : IsKernel V ν K)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → X → ℝ} (he : IsONB V ν e) {f : X → ℝ}
    (hf : AEStronglyMeasurable f ν) {B : ℝ} (hB : ∀ᵐ x ∂ν, |f x| ≤ B) :
    ∫ x, ∫ y, (f x - f y) ^ 2 * K x y ^ 2 ∂ν ∂ν =
      2 * (∑ i, ∫ x, f x ^ 2 * e i x ^ 2 ∂ν - ∑ i, ∑ j, (∫ x, f x * e i x * e j x ∂ν) ^ 2) := by
  have hf2 : AEStronglyMeasurable (fun x ↦ f x ^ 2) ν := hf.pow 2
  have hB2 : ∀ᵐ x ∂ν, |f x ^ 2| ≤ B ^ 2 := by
    filter_upwards [hB] with x hx
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h0 : ∀ i j, Integrable (fun y ↦ e i y * e j y) ν :=
    fun i j ↦ hV.integrable_mul (he.mem i) (he.mem j)
  have h1 : ∀ i j, Integrable (fun y ↦ f y * (e i y * e j y)) ν :=
    fun i j ↦ hV.integrable_bdd_mul hf hB (he.mem i) (he.mem j)
  have h2 : ∀ i j, Integrable (fun y ↦ f y ^ 2 * (e i y * e j y)) ν :=
    fun i j ↦ hV.integrable_bdd_mul hf2 hB2 (he.mem i) (he.mem j)
  set a : ι → ι → ℝ := fun i j ↦ ∫ y, f y * (e i y * e j y) ∂ν with ha
  set b : ι → ι → ℝ := fun i j ↦ ∫ y, f y ^ 2 * (e i y * e j y) ∂ν with hb
  have hterm : ∀ i j, Integrable (fun x ↦
      f x ^ 2 * (e i x * e j x) * (if i = j then 1 else 0)
        - 2 * (f x * (e i x * e j x)) * a i j + e i x * e j x * b i j) ν := fun i j ↦
    ((((h2 i j).mul_const _).sub (((h1 i j).const_mul 2).mul_const _)).add
      ((h0 i j).mul_const _))
  have hval : ∀ i j, ∫ x, (f x ^ 2 * (e i x * e j x) * (if i = j then 1 else 0)
        - 2 * (f x * (e i x * e j x)) * a i j + e i x * e j x * b i j) ∂ν =
      (if i = j then 2 * b i j else 0) - 2 * a i j ^ 2 := by
    intro i j
    rw [integral_add, integral_sub, integral_mul_const, integral_mul_const, integral_mul_const,
      integral_const_mul, he.integral_mul]
    · split_ifs <;> ring
    · exact (h2 i j).mul_const _
    · exact ((h1 i j).const_mul 2).mul_const _
    · exact ((h2 i j).mul_const _).sub (((h1 i j).const_mul 2).mul_const _)
    · exact (h0 i j).mul_const _
  have hbi : ∀ i, ∫ x, f x ^ 2 * e i x ^ 2 ∂ν = b i i := fun i ↦ by simp only [hb, sq (e i _)]
  have haij : ∀ i j, ∫ x, f x * e i x * e j x ∂ν = a i j := fun i j ↦ by
    simp only [ha, mul_assoc]
  simp only [fun x ↦ (hK.integral_sub_sq_mul_sq_inner hV he hf hB x).2, hbi, haij]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm i j,
    mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hterm i j,
    Finset.sum_congr rfl fun j _ ↦ hval i j, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mul_sum]
  simp

/-- Parseval's identity in `V`. -/
private theorem IsONB.integral_sq (hV : IsL2Space V ν) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι → X → ℝ} (he : IsONB V ν e) {g : X → ℝ} (hg : g ∈ V) :
    ∫ x, g x ^ 2 ∂ν = ∑ j, (∫ x, g x * e j x ∂ν) ^ 2 := by
  have h : (fun x ↦ g x ^ 2) = fun x ↦ ∑ j, (∫ y, g y * e j y ∂ν) * (g x * e j x) := by
    funext x
    rw [sq]
    conv_lhs => arg 2; rw [he.span g hg x]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h, integral_finsetSum _ fun j _ ↦ (hV.integrable_mul hg (he.mem j)).const_mul _]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, sq]

/-- The estimate behind Theorem 17: if multiplication by `f` maps `W ≤ V` to `V`, the integral of
`|f(x) - f(y)|² K(x, y)²` is at most `2 sup |f|² (dim V - dim W)`. -/
theorem IsKernel.integral_sub_sq_mul_sq_le (hV : IsL2Space V ν) (hK : IsKernel V ν K)
    (hW : W ≤ V) {f : X → ℝ} (hf : AEStronglyMeasurable f ν) {B : ℝ} (hB : ∀ᵐ x ∂ν, |f x| ≤ B)
    (hfW : ∀ g ∈ W, f * g ∈ V) :
    ∫ x, ∫ y, (f x - f y) ^ 2 * K x y ^ 2 ∂ν ∂ν ≤
      2 * B ^ 2 * (Module.finrank ℝ V - Module.finrank ℝ W) := by
  have := hV.finiteDimensional
  obtain ⟨e, he, heW⟩ := hV.exists_isONB_sum hW
  have hle : Module.finrank ℝ W ≤ Module.finrank ℝ V := Submodule.finrank_mono hW
  have hin : ∀ i, ∫ x, f x ^ 2 * e (Sum.inl i) x ^ 2 ∂ν -
      ∑ j, (∫ x, f x * e (Sum.inl i) x * e j x ∂ν) ^ 2 = 0 := fun i ↦ by
    have h := he.integral_sq hV (hfW _ (heW.mem i))
    simp only [Pi.mul_apply, Function.comp_apply, mul_pow] at h
    rw [h, sub_self]
  have hout : ∀ i, ∫ x, f x ^ 2 * e (Sum.inr i) x ^ 2 ∂ν -
      ∑ j, (∫ x, f x * e (Sum.inr i) x * e j x ∂ν) ^ 2 ≤ B ^ 2 := fun i ↦ by
    refine (sub_le_self _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans ?_
    have hi : Integrable (fun x ↦ e (Sum.inr i) x ^ 2) ν :=
      (hV.memLp _ (he.mem _)).integrable_sq
    have h1 : ∫ x, e (Sum.inr i) x ^ 2 ∂ν = 1 := by
      simp only [sq]
      rw [he.integral_mul, ite_eq_left rfl]
    calc ∫ x, f x ^ 2 * e (Sum.inr i) x ^ 2 ∂ν ≤ ∫ x, B ^ 2 * e (Sum.inr i) x ^ 2 ∂ν := by
          refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ by positivity)
            (hi.const_mul _) ?_
          filter_upwards [hB] with x hx
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hx 2
      _ = B ^ 2 := by rw [integral_const_mul, h1, mul_one]
  rw [hK.integral_sub_sq_mul_sq hV he hf hB, ← Finset.sum_sub_distrib, Fintype.sum_sum_type]
  simp only [hin, Finset.sum_const_zero, zero_add]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hout i) zero_le_two).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hle]
  ring

end Abstract

variable {m : ℕ} {M : Set (Rn m)}

/-- With the weight `φ = 0` the measure `e^{-kφ} μ` is `μ`. -/
theorem weightedMeasure_zero {X : Type*} [MeasurableSpace X] (μ : Measure X) (k : ℕ) :
    weightedMeasure μ (fun _ ↦ 0) k = μ := by
  simp [weightedMeasure]

/-- The weighted measures `e^{-kφ} μ` live on the same sets as `μ`. -/
theorem weightedMeasure_compl_eq_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {φ : X → ℝ} {S : Set X} (hS : μ Sᶜ = 0) (k : ℕ) : weightedMeasure μ φ k Sᶜ = 0 :=
  withDensity_absolutelyContinuous μ _ hS

/-- The weighted measures of a weighted measure are finite. -/
theorem IsWeightedMeasure.isFiniteMeasure_weightedMeasure {μ : Measure M} {φ : M → ℝ}
    (h : IsWeightedMeasure M μ φ) (k : ℕ) : IsFiniteMeasure (weightedMeasure μ φ k) := by
  have := h.isFiniteMeasure
  obtain ⟨S, hS, hS0⟩ := h.exists_isCompact
  have hc : Continuous fun x : M ↦ Real.exp (-(k * φ x)) := by
    have := h.continuous
    fun_prop
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hc.continuousOn
  refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top
    (b := ∫⁻ _, ENNReal.ofReal C ∂μ) ?_ (lintegral_mono_ae ?_))
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  · filter_upwards [mem_ae_iff.2 hS0] with x hx
    exact ENNReal.ofReal_le_ofReal ((Real.le_norm_self _).trans (hC x hx))

/-- `H_j(M)` is a subspace of `L²(e^{-kφ} μ)`. -/
theorem IsWeightedMeasure.isL2Space {μ : Measure M} {φ : M → ℝ} (h : IsWeightedMeasure M μ φ)
    (j k : ℕ) : IsL2Space (polySpace M j) (weightedMeasure μ φ k) := by
  have := h.isFiniteMeasure_weightedMeasure k
  obtain ⟨S, hS, hS0⟩ := h.exists_isCompact
  refine ⟨finiteDimensional_polySpace j, fun f hf ↦ ?_, fun f hf hf0 ↦ ?_⟩
  · exact memLp_of_continuous_of_compl hS (weightedMeasure_compl_eq_zero hS0 k)
      (continuous_of_mem_polySpace hf) 2
  · obtain ⟨p, _, rfl⟩ := mem_polySpace_iff.1 hf
    refine h.nondegenerate p ?_
    have hm : Measurable fun x : M ↦ ENNReal.ofReal (Real.exp (-(k * φ x))) := by
      have := h.continuous
      exact ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))
    have h1 := (ae_withDensity_iff hm).1 hf0
    filter_upwards [h1] with x hx
    exact hx (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

/-- The integral of `dist(x, y)² K(x, y)²`, coordinate by coordinate. -/
theorem integrable_dist_sq_mul_sq {ν : Measure M} {j : ℕ} (hV : IsL2Space (polySpace M j) ν)
    {R : ℝ} (hR : ∀ᵐ x : M ∂ν, ‖(x : Rn m)‖ ≤ R) {K : M → M → ℝ}
    (hK : IsKernel (polySpace M j) ν K) :
    (∀ x, Integrable (fun y ↦ dist x y ^ 2 * K x y ^ 2) ν) ∧
      Integrable (fun x ↦ ∫ y, dist x y ^ 2 * K x y ^ 2 ∂ν) ν ∧
      ∫ x, ∫ y, dist x y ^ 2 * K x y ^ 2 ∂ν ∂ν =
        ∑ i : Fin m, ∫ x, ∫ y, ((x : Rn m) i - (y : Rn m) i) ^ 2 * K x y ^ 2 ∂ν ∂ν := by
  have hf : ∀ i : Fin m, AEStronglyMeasurable (fun x : M ↦ (x : Rn m) i) ν := fun i ↦
    (continuous_of_mem_polySpace (coord_mem_polySpace i)).aestronglyMeasurable
  have hB : ∀ i : Fin m, ∀ᵐ x : M ∂ν, |(x : Rn m) i| ≤ R := fun i ↦ by
    filter_upwards [hR] with x hx
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ i).trans hx
  obtain ⟨e, he⟩ := hV.exists_isONB
  have h1 := fun i x ↦ (hK.integral_sub_sq_mul_sq_inner hV he (hf i) (hB i) x).1
  have h2 := fun i ↦ hK.integrable_integral_sub_sq_mul_sq hV (hf i) (hB i)
  have hd : ∀ x y : M, dist x y ^ 2 * K x y ^ 2 =
      ∑ i : Fin m, ((x : Rn m) i - (y : Rn m) i) ^ 2 * K x y ^ 2 := fun x y ↦ by
    rw [Subtype.dist_eq, EuclideanSpace.dist_sq_eq, Finset.sum_mul]
    simp only [Real.dist_eq, sq_abs]
  have hin : ∀ x, ∫ y, dist x y ^ 2 * K x y ^ 2 ∂ν =
      ∑ i : Fin m, ∫ y, ((x : Rn m) i - (y : Rn m) i) ^ 2 * K x y ^ 2 ∂ν := fun x ↦ by
    simp only [hd]
    exact integral_finsetSum _ fun i _ ↦ h1 i x
  refine ⟨fun x ↦ ?_, ?_, ?_⟩
  · simp only [hd]
    exact integrable_finsetSum _ fun i _ ↦ h1 i x
  · simp only [hin]
    exact integrable_finsetSum _ fun i _ ↦ h2 i
  · simp only [hin]
    exact integral_finsetSum _ fun i _ ↦ h2 i

/-- The off-diagonal estimate in terms of the increments of the dimension. It holds for every
finite non-degenerate measure with support in a ball. -/
theorem integral_dist_sq_mul_sq_le {ν : Measure M} [IsFiniteMeasure ν] {k : ℕ}
    (hV : IsL2Space (polySpace M (k + 1)) ν) {R : ℝ} (hR : ∀ᵐ x : M ∂ν, ‖(x : Rn m)‖ ≤ R)
    {K : M → M → ℝ} (hK : IsKernel (polySpace M (k + 1)) ν K) :
    ∫ x, ∫ y, dist x y ^ 2 * K x y ^ 2 ∂ν ∂ν ≤
      2 * m * R ^ 2 * (dimPoly M (k + 1) - dimPoly M k) := by
  rw [(integrable_dist_sq_mul_sq hV hR hK).2.2]
  have h : ∀ i : Fin m,
      ∫ x, ∫ y, ((x : Rn m) i - (y : Rn m) i) ^ 2 * K x y ^ 2 ∂ν ∂ν ≤
        2 * R ^ 2 * (dimPoly M (k + 1) - dimPoly M k) := fun i ↦ by
    refine hK.integral_sub_sq_mul_sq_le (f := fun x : M ↦ (x : Rn m) i) hV
      (polySpace_mono (Nat.le_succ k))
      (continuous_of_mem_polySpace (coord_mem_polySpace i)).aestronglyMeasurable ?_
      fun g hg ↦ ?_
    · filter_upwards [hR] with x hx
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le _ i).trans hx
    · rw [add_comm k 1]
      exact mul_mem_polySpace (coord_mem_polySpace i) hg
  refine (Finset.sum_le_sum fun i _ ↦ h i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The off-diagonal estimate in degree `k ≥ 1`, from a bound `C` of the relative increments of
the dimension. -/
theorem integral_dist_sq_mul_sq_le_div {ν : Measure M} [IsFiniteMeasure ν] {k : ℕ} (hk : 1 ≤ k)
    (hV : IsL2Space (polySpace M k) ν) {R : ℝ} (hR : ∀ᵐ x : M ∂ν, ‖(x : Rn m)‖ ≤ R)
    {K : M → M → ℝ} (hK : IsKernel (polySpace M k) ν K) {C : ℝ}
    (hC : ∀ j : ℕ, (dimPoly M (j + 1) : ℝ) - dimPoly M j ≤
      C * (dimPoly M (j + 1) / (j + 1))) :
    ∫ x, ∫ y, dist x y ^ 2 * K x y ^ 2 ∂ν ∂ν ≤ 2 * m * R ^ 2 * (C * (dimPoly M k / k)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by lia⟩
  refine (integral_dist_sq_mul_sq_le hV hR hK).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact_mod_cast hC j

/-- **Theorem 17.** Let `M` be an `n`-dimensional real algebraic variety, possibly singular, and
let `ν k` be finite non-degenerate measures on `M` with support in a fixed compact set. Then `k⁻ⁿ
∬ K_k(x, y)² |x - y|² ≤ C / k`. -/
theorem theorem17 {n : ℕ} (hM : HasAlgebraicDimLE n M) {ν : ℕ → Measure M}
    (hν : ∀ k, IsFiniteMeasure (ν k)) (hV : ∀ k, IsL2Space (polySpace M k) (ν k))
    {S : Set M} (hS : IsCompact S) (hνS : ∀ k, ν k Sᶜ = 0) {K : ℕ → M → M → ℝ}
    (hK : ∀ k, IsKernel (polySpace M k) (ν k) (K k)) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
      ((k : ℝ) ^ n)⁻¹ * ∫ x, ∫ y, K k x y ^ 2 * dist x y ^ 2 ∂ν k ∂ν k ≤ C / k := by
  obtain ⟨R, hR⟩ := hS.exists_bound_of_continuousOn (f := fun x : M ↦ (x : Rn m))
    continuous_subtypeVal.continuousOn
  obtain ⟨C, _, hC⟩ := hM.exists_dimPoly_succ_sub_le
  refine ⟨2 * m * R ^ 2 * C, fun k hk ↦ ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by lia⟩
  have := hν (j + 1)
  have hR' : ∀ᵐ x : M ∂ν (j + 1), ‖(x : Rn m)‖ ≤ R := by
    filter_upwards [mem_ae_iff.2 (hνS (j + 1))] with x hx
    exact hR x hx
  have h := integral_dist_sq_mul_sq_le (hV (j + 1)) hR' (hK (j + 1))
  simp only [mul_comm (dist _ _ ^ 2)] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (hC j) (by positivity))
  refine (mul_le_mul_of_nonneg_left h' (by positivity)).trans_eq ?_
  push_cast
  have : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- A weighted measure lives on a compact set on which the variable and the weight are bounded. -/
theorem IsWeightedMeasure.exists_isCompact_bounds {μ : Measure M} {φ : M → ℝ}
    (h : IsWeightedMeasure M μ φ) : ∃ S : Set M, IsCompact S ∧ μ Sᶜ = 0 ∧
      (∃ R, ∀ x ∈ S, ‖(x : Rn m)‖ ≤ R) ∧ ∃ c, ∀ x ∈ S, |φ x| ≤ c := by
  obtain ⟨S, hS, hS0⟩ := h.exists_isCompact
  exact ⟨S, hS, hS0, hS.exists_bound_of_continuousOn (f := fun x : M ↦ (x : Rn m))
    continuous_subtypeVal.continuousOn, hS.exists_bound_of_continuousOn h.continuous.continuousOn⟩

/-- The kernels of the spaces `H_k` are positive on the diagonal. -/
theorem IsPolyKernel.diag_pos {μ : Measure M} {φ : M → ℝ} {K : ℕ → M → M → ℝ}
    (hK : IsPolyKernel M μ φ K) (h : IsWeightedMeasure M μ φ) (k : ℕ) (x : M) : 0 < K k x x :=
  (hK k).diag_pos (h.isL2Space k k) (const_mem_polySpace 1 k) one_ne_zero

/-- The first marginal of the transport plans: an inequality of Plancherel–Pólya type in degree
`j + 1` bounds the second moment of the kernel of `H_j` at the points of `s`. -/
theorem sum_integral_dist_sq_mul_le {ν : Measure M} [IsFiniteMeasure ν] {S : Set M}
    (hS : IsCompact S) (hS0 : ν Sᶜ = 0) {R : ℝ} (hR : ∀ᵐ x : M ∂ν, ‖(x : Rn m)‖ ≤ R) {j : ℕ}
    (hV : IsL2Space (polySpace M j) ν) {K : M → M → ℝ} (hK : IsKernel (polySpace M j) ν K)
    (s : Finset M) (w : M → ℝ) {D : ℝ}
    (hB : ∀ f ∈ polySpace M (j + 1), ∑ a ∈ s, f a ^ 2 * w a ≤ D * ∫ x, f x ^ 2 ∂ν) :
    ∑ a ∈ s, ∫ x, dist a x ^ 2 * K a x ^ 2 * w a ∂ν ≤
      D * ∫ x, ∫ y, dist x y ^ 2 * K x y ^ 2 ∂ν ∂ν := by
  have hint : ∀ f : M → ℝ, Continuous f → Integrable f ν := fun f hf ↦
    integrable_of_continuous_of_compl hS hS0 hf
  have hKc : ∀ a, Continuous (K a) := fun a ↦ continuous_of_mem_polySpace (hK.mem a)
  have hc : ∀ a, Continuous fun x ↦ dist a x ^ 2 * K a x ^ 2 * w a := fun a ↦ by
    have := hKc a
    fun_prop
  have hpt : ∀ x, ∑ a ∈ s, dist a x ^ 2 * K a x ^ 2 * w a ≤
      D * ∫ y, dist x y ^ 2 * K x y ^ 2 ∂ν := by
    intro x
    let g : Fin m → M → ℝ := fun i y ↦ ((y : Rn m) i - (x : Rn m) i) * K x y
    have hg : ∀ i, g i ∈ polySpace M (j + 1) := fun i ↦ by
      rw [add_comm]
      exact mul_mem_polySpace (j := 1) (f := fun y : M ↦ (y : Rn m) i - (x : Rn m) i)
        ((polySpace M 1).sub_mem (coord_mem_polySpace i) (const_mem_polySpace _ 1)) (hK.mem x)
    have hd : ∀ y : M, ∑ i : Fin m, g i y ^ 2 = dist x y ^ 2 * K x y ^ 2 := fun y ↦ by
      rw [dist_comm, Subtype.dist_eq, EuclideanSpace.dist_sq_eq, Finset.sum_mul]
      simp only [g, Real.dist_eq, sq_abs, mul_pow]
    have hgi : ∀ i, Integrable (fun y ↦ g i y ^ 2) ν := fun i ↦
      hint _ ((continuous_of_mem_polySpace (hg i)).pow 2)
    calc ∑ a ∈ s, dist a x ^ 2 * K a x ^ 2 * w a
        = ∑ i : Fin m, ∑ a ∈ s, g i a ^ 2 * w a := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.sum_mul, hd, hK.symm hV a x, dist_comm]
      _ ≤ ∑ i : Fin m, D * ∫ y, g i y ^ 2 ∂ν := Finset.sum_le_sum fun i _ ↦ hB _ (hg i)
      _ = D * ∫ y, dist x y ^ 2 * K x y ^ 2 ∂ν := by
          rw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ ↦ hgi i]
          simp only [hd]
  rw [← integral_finsetSum _ fun a _ ↦ hint _ (hc a), ← integral_const_mul]
  exact integral_mono (integrable_finsetSum _ fun a _ ↦ hint _ (hc a))
    ((integrable_dist_sq_mul_sq hV hR hK).2.1.const_mul D) hpt

/-- The first marginal for the normalized kernels `K(a, ·) / √(w a)`. -/
theorem sum_integral_dist_sq_mul_div_sqrt_le {ν : Measure M} [IsFiniteMeasure ν] {S : Set M}
    (hS : IsCompact S) (hS0 : ν Sᶜ = 0) {R : ℝ} (hR : ∀ᵐ x : M ∂ν, ‖(x : Rn m)‖ ≤ R) {j : ℕ}
    (hV : IsL2Space (polySpace M j) ν) {K : M → M → ℝ} (hK : IsKernel (polySpace M j) ν K)
    (s : Finset M) {w : M → ℝ} (hw : ∀ a, 0 ≤ w a) {D : ℝ}
    (hB : ∀ f ∈ polySpace M (j + 1), ∑ a ∈ s, f a ^ 2 / w a ≤ D * ∫ x, f x ^ 2 ∂ν) :
    ∑ a ∈ s, ∫ x, dist a x ^ 2 * (K a x / √(w a)) ^ 2 ∂ν ≤
      D * ∫ x, ∫ y, dist x y ^ 2 * K x y ^ 2 ∂ν ∂ν := by
  have h : ∀ a x, dist a x ^ 2 * (K a x / √(w a)) ^ 2 =
      dist a x ^ 2 * K a x ^ 2 * (w a)⁻¹ := fun a x ↦ by
    rw [div_pow, Real.sq_sqrt (hw a), div_eq_mul_inv, mul_assoc]
  simp only [h]
  exact sum_integral_dist_sq_mul_le hS hS0 hR hV hK s _ fun f hf ↦ by
    simpa only [div_eq_mul_inv] using hB f hf

/-- The arithmetic at the end of the transport estimates. -/
theorem inv_mul_sqrt_mul_le {N k E F P Q : ℝ} (hN : 0 < N) (hk : 0 < k) (hE : 0 ≤ E)
    (hF : 0 ≤ F) (hQ : 0 ≤ Q) (hPE : P ≤ E * (N / k)) (hQF : Q ≤ F * N) :
    N⁻¹ * √(P * Q) ≤ √(E * F) / √k := by
  have h : P * Q ≤ E * F * N ^ 2 / k := by
    refine (mul_le_mul hPE hQF hQ (by positivity)).trans_eq ?_
    ring
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by positivity)).trans_eq ?_
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (mul_nonneg hE hF), Real.sqrt_sq hN.le]
  field_simp

end RealSampling
