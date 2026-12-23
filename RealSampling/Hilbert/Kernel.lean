/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Defs

/-!
# Finite-dimensional spaces with a reproducing kernel

Elementary theory of the reproducing kernel of a finite-dimensional space of functions in `L²(ν)`,
and the canonical dual frame. See `blueprint/M02_Kernel.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {X : Type*} [MeasurableSpace X]

/-- `V` is a finite-dimensional space of functions which is a subspace of `L²(ν)`: a function of
`V` that vanishes almost everywhere is zero. -/
structure IsL2Space (V : Submodule ℝ (X → ℝ)) (ν : Measure X) : Prop where
  finiteDimensional : FiniteDimensional ℝ V
  memLp : ∀ f ∈ V, MemLp f 2 ν
  eq_zero : ∀ f ∈ V, f =ᵐ[ν] 0 → f = 0

variable {V W : Submodule ℝ (X → ℝ)} {ν ν' : Measure X} {K K' : X → X → ℝ}

theorem IsL2Space.integrable_mul (hV : IsL2Space V ν) {f g : X → ℝ} (hf : f ∈ V) (hg : g ∈ V) :
    Integrable (fun x ↦ f x * g x) ν := by
  sorry

theorem IsL2Space.mono (hW : IsL2Space W ν) (h : V ≤ W) : IsL2Space V ν := by
  sorry

theorem IsL2Space.integral_sq_pos (hV : IsL2Space V ν) {f : X → ℝ} (hf : f ∈ V) (h0 : f ≠ 0) :
    0 < ∫ x, f x ^ 2 ∂ν := by
  sorry

/-- An orthonormal basis of `V`, as a family of functions. -/
structure IsONB (V : Submodule ℝ (X → ℝ)) (ν : Measure X) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → X → ℝ) : Prop where
  mem : ∀ i, e i ∈ V
  integral_mul : ∀ i j, ∫ x, e i x * e j x ∂ν = if i = j then 1 else 0
  span : ∀ f ∈ V, ∀ x, f x = ∑ i, (∫ y, f y * e i y ∂ν) * e i x

theorem IsL2Space.exists_isONB (hV : IsL2Space V ν) :
    ∃ e : Fin (Module.finrank ℝ V) → X → ℝ, IsONB V ν e := by
  sorry

/-- An orthonormal basis of `W` whose first elements are an orthonormal basis of `V ≤ W`. -/
theorem IsL2Space.exists_isONB_sum (hW : IsL2Space W ν) (h : V ≤ W) :
    ∃ e : Fin (Module.finrank ℝ V) ⊕ Fin (Module.finrank ℝ W - Module.finrank ℝ V) → X → ℝ,
      IsONB W ν e ∧ IsONB V ν (e ∘ Sum.inl) := by
  sorry

/-- The kernel in terms of an orthonormal basis. -/
theorem IsKernel.eq_sum (hV : IsL2Space V ν) (hK : IsKernel V ν K) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {e : ι → X → ℝ} (he : IsONB V ν e) (x y : X) : K x y = ∑ i, e i x * e i y := by
  sorry

theorem exists_isKernel (hV : IsL2Space V ν) : ∃ K, IsKernel V ν K := by
  sorry

theorem IsKernel.unique (hV : IsL2Space V ν) (hK : IsKernel V ν K) (hK' : IsKernel V ν K') :
    K = K' := by
  sorry

theorem IsKernel.symm (hV : IsL2Space V ν) (hK : IsKernel V ν K) (x y : X) : K x y = K y x := by
  sorry

theorem IsKernel.diag_eq (hK : IsKernel V ν K) (x : X) : K x x = ∫ y, K x y ^ 2 ∂ν := by
  sorry

theorem IsKernel.diag_nonneg (hK : IsKernel V ν K) (x : X) : 0 ≤ K x x := by
  sorry

theorem IsKernel.diag_pos (hV : IsL2Space V ν) (hK : IsKernel V ν K) {f : X → ℝ} (hf : f ∈ V)
    {x : X} (hx : f x ≠ 0) : 0 < K x x := by
  sorry

/-- The extremal property (1.7) of the kernel, the inequality. -/
theorem IsKernel.sq_le (hV : IsL2Space V ν) (hK : IsKernel V ν K) {f : X → ℝ} (hf : f ∈ V) (x : X) :
    f x ^ 2 ≤ K x x * ∫ y, f y ^ 2 ∂ν := by
  sorry

/-- The extremal property (1.7) of the kernel: `K(x, x)` is the supremum of `|f(x)|² / ‖f‖²`. -/
theorem IsKernel.isGreatest_diag (hV : IsL2Space V ν) (hK : IsKernel V ν K) {x : X}
    (hx : 0 < K x x) :
    IsGreatest {t : ℝ | ∃ f ∈ V, f ≠ 0 ∧ t = f x ^ 2 / ∫ y, f y ^ 2 ∂ν} (K x x) := by
  sorry

/-- The integral of `K(x, x)` is the dimension of `V`. -/
theorem IsKernel.integral_diag (hV : IsL2Space V ν) (hK : IsKernel V ν K) :
    ∫ x, K x x ∂ν = Module.finrank ℝ V := by
  sorry

theorem IsKernel.integrable_diag (hV : IsL2Space V ν) (hK : IsKernel V ν K) :
    Integrable (fun x ↦ K x x) ν := by
  sorry

/-- Comparison principle: a larger space and a smaller norm have a larger kernel. -/
theorem IsKernel.diag_le_mul (hV : IsL2Space V ν) (hW : IsL2Space W ν') (hK : IsKernel V ν K)
    (hK' : IsKernel W ν' K') (h : V ≤ W) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ f ∈ V, ∫ x, f x ^ 2 ∂ν' ≤ C * ∫ x, f x ^ 2 ∂ν) (x : X) :
    K x x ≤ C * K' x x := by
  sorry

/-- **The dual frame.** If the vectors `v a`, `a ∈ s`, satisfy the lower frame inequality with
constant `A`, there are `g a ∈ V` with `f = ∑ ⟨f, v a⟩ g a`, with `‖g a‖² ≤ 1 / A` and `0 ≤ ⟨v a,
g a⟩ ≤ 1` (the claim on p. 814). -/
theorem IsL2Space.exists_dual_frame (hV : IsL2Space V ν) {ι : Type*} (s : Finset ι)
    {v : ι → X → ℝ} (hv : ∀ a ∈ s, v a ∈ V) {A : ℝ} (hA : 0 < A)
    (h : ∀ f ∈ V, A * ∫ x, f x ^ 2 ∂ν ≤ ∑ a ∈ s, (∫ x, f x * v a x ∂ν) ^ 2) :
    ∃ g : ι → X → ℝ, (∀ a ∈ s, g a ∈ V ∧ ∫ x, g a x ^ 2 ∂ν ≤ A⁻¹ ∧
        0 ≤ ∫ x, v a x * g a x ∂ν ∧ ∫ x, v a x * g a x ∂ν ≤ 1) ∧
      ∀ f ∈ V, ∀ x, f x = ∑ a ∈ s, (∫ y, f y * v a y ∂ν) * g a x := by
  sorry

/-- **The dual basis of a Riesz sequence.** -/
theorem IsL2Space.exists_dual_basis (hV : IsL2Space V ν) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {v : ι → X → ℝ} (hv : ∀ a ∈ s, v a ∈ V) {A : ℝ} (hA : 0 < A)
    (h : ∀ c : ι → ℝ, A * ∑ a ∈ s, c a ^ 2 ≤ ∫ x, (∑ a ∈ s, c a * v a x) ^ 2 ∂ν) :
    ∃ g : ι → X → ℝ, ∀ a ∈ s, g a ∈ Submodule.span ℝ (v '' s) ∧ ∫ x, g a x ^ 2 ∂ν ≤ A⁻¹ ∧
      ∀ b ∈ s, ∫ x, v b x * g a x ∂ν = if b = a then 1 else 0 := by
  sorry

end RealSampling
