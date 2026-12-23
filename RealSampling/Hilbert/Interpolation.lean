/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Hilbert.OffDiagonal
public import RealSampling.Hilbert.Transport
public import RealSampling.Equilibrium

/-!
# Necessary condition for interpolation

Theorem 5 of Berman and Ortega-Cerdà, *Sampling of real multivariate polynomials and
pluripotential theory*: the density of an interpolation sequence is at most the limit of the
Bergman measures. The dual basis of the normalized kernels gives a transport plan between the
measures of the points and measures below the Bergman measures. The file has the proof of the
paper, from the Plancherel–Pólya inequality in degree `k + 1`, and a version for all weighted
measures, which splits off the part of the kernels orthogonal to `H_{k-1}`. See
`blueprint/M05_Interpolation.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m : ℕ} {M : Set (Rn m)} {μ : Measure M} {φ : M → ℝ} {K : ℕ → M → M → ℝ}
  {Λ : ℕ → Finset M}

/-- An interpolating set of degree `k` has at most `N_k` points. -/
theorem IsInterpolating.card_le (hμ : IsWeightedMeasure M μ φ)
    (hΛ : IsInterpolating M μ φ K Λ) (hK : IsPolyKernel M μ φ K) {k : ℕ} (hk : 1 ≤ k) :
    (Λ k).card ≤ dimPoly M k := by
  obtain ⟨C, hC, h⟩ := hΛ
  have hV := hμ.isL2Space k k
  have := hV.finiteDimensional
  set v : M → M → ℝ := fun a x ↦ K k a x / √(K k a a) with hv
  have hvmem : ∀ a, v a ∈ polySpace M k := fun a ↦ (hK k).div_const_mem a _
  have hli : LinearIndependent ℝ fun a : Λ k ↦ (⟨v a, hvmem a⟩ : polySpace M k) := by
    refine Fintype.linearIndependent_iff.2 fun c hc a ↦ ?_
    let d : M → ℝ := fun b ↦ if hb : b ∈ Λ k then c ⟨b, hb⟩ else 0
    have hd : ∀ b : Λ k, d b = c b := fun b ↦ by simp [d]
    have h0 : ∀ x, ∑ b ∈ Λ k, d b * v b x = 0 := fun x ↦ by
      have := congrFun (congrArg Subtype.val hc) x
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at this
      rw [← this, ← Finset.sum_coe_sort]
      simp only [hd]
    have h1 := (h k hk d).1
    simp only [hv] at h0
    simp only [h0, zero_pow two_ne_zero, integral_zero] at h1
    have h2 : ∑ b ∈ Λ k, d b ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h1 (inv_pos.2 hC))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h2
    rw [← hd a]
    exact pow_eq_zero_iff two_ne_zero |>.1 (h2 a a.property)
  have := hli.fintype_card_le_finrank
  rwa [Fintype.card_coe] at this

/-- The Plancherel–Pólya inequality (3.2). -/
theorem IsInterpolating.exists_sum_le (hμ : IsWeightedMeasure M μ φ)
    (hΛ : IsInterpolating M μ φ K Λ) (hK : IsPolyKernel M μ φ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ f ∈ polySpace M k,
      ∑ a ∈ Λ k, f a ^ 2 / K k a a ≤ C * ∫ x, f x ^ 2 ∂weightedMeasure μ φ k := by
  obtain ⟨C, hC, h⟩ := hΛ
  refine ⟨C, hC, fun k hk f hf ↦ ?_⟩
  have hV := hμ.isL2Space k k
  set ν := weightedMeasure μ φ k
  set c : M → ℝ := fun a ↦ f a / √(K k a a) with hc
  set v : M → M → ℝ := fun a x ↦ K k a x / √(K k a a) with hv
  set u : M → ℝ := fun x ↦ ∑ a ∈ Λ k, c a * v a x with hu
  have hvmem : ∀ a, v a ∈ polySpace M k := fun a ↦ (hK k).div_const_mem a _
  have humem : u ∈ polySpace M k := by
    have : u = ∑ a ∈ Λ k, c a • v a := by
      funext x
      simp [hu]
    rw [this]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (hvmem a)
  have hfv : ∀ a, ∫ x, f x * v a x ∂ν = c a := fun a ↦ by
    simp only [hc]
    rw [← (hK k).reproducing f hf a, ← integral_div]
    congr 1 with x
    simp only [hv]
    ring
  have hsum : ∑ a ∈ Λ k, f a ^ 2 / K k a a = ∑ a ∈ Λ k, c a ^ 2 :=
    Finset.sum_congr rfl fun a _ ↦ by
      simp only [hc, div_pow, Real.sq_sqrt (hK.diag_pos hμ k a).le]
  have hfu : ∫ x, f x * u x ∂ν = ∑ a ∈ Λ k, c a ^ 2 := by
    simp only [hu, Finset.mul_sum, mul_left_comm (f _)]
    rw [integral_finsetSum _ fun a _ ↦ (hV.integrable_mul hf (hvmem a)).const_mul _]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [integral_const_mul, hfv, sq]
  have huu : ∫ x, u x ^ 2 ∂ν ≤ C * ∑ a ∈ Λ k, c a ^ 2 := (h k hk c).2
  have hff : Integrable (fun x ↦ f x ^ 2) ν := (hV.memLp f hf).integrable_sq
  have hui : Integrable (fun x ↦ u x ^ 2) ν := (hV.memLp u humem).integrable_sq
  have hfui := hV.integrable_mul hf humem
  have h0 : 0 ≤ ∫ x, (C * f x - u x) ^ 2 ∂ν := integral_nonneg fun x ↦ sq_nonneg _
  have hexp : ∫ x, (C * f x - u x) ^ 2 ∂ν =
      C ^ 2 * ∫ x, f x ^ 2 ∂ν - 2 * C * ∫ x, f x * u x ∂ν + ∫ x, u x ^ 2 ∂ν := by
    have : (fun x ↦ (C * f x - u x) ^ 2) =
        fun x ↦ C ^ 2 * f x ^ 2 - 2 * C * (f x * u x) + u x ^ 2 := by
      funext x
      ring
    rw [this, integral_add, integral_sub, integral_const_mul, integral_const_mul]
    · exact hff.const_mul _
    · exact hfui.const_mul _
    · exact (hff.const_mul _).sub (hfui.const_mul _)
    · exact hui
  rw [hexp, hfu] at h0
  rw [hsum]
  refine le_of_mul_le_mul_left ?_ hC
  nlinarith

/-- The dual functions of the normalized kernels of an interpolating set, and the second marginal
of the transport plan. -/
private theorem IsInterpolating.exists_dual (hμ : IsWeightedMeasure M μ φ)
    (hK : IsPolyKernel M μ φ K) (hΛ : IsInterpolating M μ φ K Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∃ g : M → M → ℝ,
      (∀ a ∈ Λ k, g a ∈ polySpace M k ∧ ∫ x, g a x ^ 2 ∂weightedMeasure μ φ k ≤ C ∧
        ∫ x, K k a x / √(K k a a) * g a x ∂weightedMeasure μ φ k = 1) ∧
      (∑ a ∈ Λ k, ∫ x, g a x ^ 2 ∂weightedMeasure μ φ k ≤ C * dimPoly M k) ∧
      ∀ x, 0 ≤ ∑ a ∈ Λ k, K k a x / √(K k a a) * g a x ∧
        ∑ a ∈ Λ k, K k a x / √(K k a a) * g a x ≤ K k x x := by
  classical
  have hcard : ∀ k, 1 ≤ k → (Λ k).card ≤ dimPoly M k := fun k hk ↦ hΛ.card_le hμ hK hk
  obtain ⟨C, hC, h⟩ := hΛ
  refine ⟨C, hC.le, fun k hk ↦ ?_⟩
  have hV := hμ.isL2Space k k
  set ν := weightedMeasure μ φ k
  set v : M → M → ℝ := fun a x ↦ K k a x / √(K k a a)
  have hvmem : ∀ a, v a ∈ polySpace M k := fun a ↦ (hK k).div_const_mem a _
  obtain ⟨g, hg⟩ := hV.exists_dual_basis (Λ k) (fun a _ ↦ hvmem a) (inv_pos.2 hC)
    fun c ↦ (h k hk c).1
  set W := Submodule.span ℝ (v '' (Λ k : Set M))
  have hWV : W ≤ polySpace M k := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, _, rfl⟩
    exact hvmem a
  have hgC : ∀ a ∈ Λ k, ∫ x, g a x ^ 2 ∂ν ≤ C := fun a ha ↦ by
    simpa only [inv_inv] using (hg a ha).2.1
  have hsum : ∑ a ∈ Λ k, ∫ x, g a x ^ 2 ∂ν ≤ C * dimPoly M k := by
    refine (Finset.sum_le_sum hgC).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard k hk) hC.le
  refine ⟨g, fun a ha ↦ ⟨hWV (hg a ha).1, hgC a ha, ?_⟩, hsum, fun x ↦ ?_⟩
  · simpa only [ite_eq_left] using (hg a ha).2.2 a ha
  have hVW := hV.mono hWV
  obtain ⟨KW, hKW⟩ := exists_isKernel hVW
  obtain ⟨α, hα⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℝ).1 (hKW.mem x)
  have hcoef : ∀ b : Λ k, α b = g b x := fun b ↦ by
    have h1 : ∫ y, KW x y * g b y ∂ν = g b x := hKW.reproducing _ (hg b b.property).1 x
    have h2 : (fun y ↦ KW x y * g b y) = fun y ↦ ∑ a : Λ k, α a * (v a y * g b y) := by
      funext y
      rw [← hα]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
    have h3 : ∀ a : Λ k, ∫ y, v a y * g b y ∂ν = if a = b then 1 else 0 := fun a ↦ by
      simpa only [Subtype.coe_inj] using (hg b b.property).2.2 a a.property
    rw [h2, integral_finsetSum _ fun (a : Λ k) _ ↦
      (hV.integrable_mul (hvmem a) (hWV (hg b b.property).1)).const_mul _] at h1
    simpa only [integral_const_mul, h3, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_eq_left] using h1
  have hdiag : KW x x = ∑ a ∈ Λ k, v a x * g a x := by
    rw [← Finset.sum_coe_sort]
    conv_lhs => rw [← hα]
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [Pi.smul_apply, smul_eq_mul, hcoef, mul_comm]
  change 0 ≤ ∑ a ∈ Λ k, v a x * g a x ∧ ∑ a ∈ Λ k, v a x * g a x ≤ K k x x
  rw [← hdiag]
  refine ⟨hKW.diag_nonneg x, ?_⟩
  simpa only [one_mul] using hKW.diag_le_mul hV (hK k) hWV zero_le_one
    (fun f _ ↦ (one_mul _).symm.le) x

/-- The estimate in the proof of Theorem 5, with the hypothesis that the paper obtains from
Corollary 13: the Plancherel–Pólya inequality holds also in degree `k + 1`. -/
theorem IsInterpolating.exists_abs_le_of_bessel (hμ : IsWeightedMeasure M μ φ)
    (hK : IsPolyKernel M μ φ K) (hΛ : IsInterpolating M μ φ K Λ)
    (hB : ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ f ∈ polySpace M (k + 1),
      ∑ a ∈ Λ k, f a ^ 2 / K k a a ≤ C * ∫ x, f x ^ 2 ∂weightedMeasure μ φ k) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∃ κ : M → ℝ, (∀ x, 0 ≤ κ x ∧ κ x ≤ K k x x) ∧
      Integrable κ (weightedMeasure μ φ k) ∧ ∀ (f : M → ℝ) (L : ℝ≥0), LipschitzWith L f →
        |(dimPoly M k : ℝ)⁻¹ * ∑ a ∈ Λ k, f a -
            (dimPoly M k : ℝ)⁻¹ * ∫ x, f x * κ x ∂weightedMeasure μ φ k| ≤ C * L / √k := by
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨0, fun k _ ↦ ⟨0, fun x ↦ (hM.false x).elim, integrable_zero _ _ _,
      fun f L _ ↦ ?_⟩⟩
    simp [Finset.eq_empty_of_isEmpty (Λ k), integral_of_isEmpty]
  have hne : M.Nonempty := nonempty_coe_sort.1 hM
  obtain ⟨S, hS, hS0, ⟨R, hR⟩, _⟩ := hμ.exists_isCompact_bounds
  obtain ⟨C, hC0, hdual⟩ := hΛ.exists_dual hμ hK
  obtain ⟨D, hD⟩ := hB
  obtain ⟨C2, hC2pos, hC2⟩ := exists_dimPoly_succ_sub_le M
  have hN : ∀ k, (0 : ℝ) < dimPoly M k := fun k ↦ by exact_mod_cast dimPoly_pos hne k
  set E : ℝ := max D 0 * (2 * m * R ^ 2 * C2) with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨√(E * C), fun k hk ↦ ?_⟩
  have := hμ.isFiniteMeasure_weightedMeasure k
  set ν := weightedMeasure μ φ k
  have hν0 : ν Sᶜ = 0 := weightedMeasure_compl_eq_zero hS0 k
  have hVk := hμ.isL2Space k k
  obtain ⟨g, hg, hQ, hκ⟩ := hdual k hk
  set v : M → M → ℝ := fun a x ↦ K k a x / √(K k a a)
  have hvmem : ∀ a, v a ∈ polySpace M k := fun a ↦ (hK k).div_const_mem a _
  have hint : Integrable (fun x ↦ ∑ a ∈ Λ k, v a x * g a x) ν :=
    integrable_finsetSum _ fun a ha ↦ hVk.integrable_mul (hvmem a) (hg a ha).1
  refine ⟨fun x ↦ ∑ a ∈ Λ k, v a x * g a x, hκ, hint, fun f L hf ↦ ?_⟩
  have hmem : ∀ h : M → ℝ, Continuous h → MemLp h 2 ν := fun h hh ↦
    memLp_of_continuous_of_compl hS hν0 hh 2
  have hvc : ∀ a, Continuous (v a) := fun a ↦ continuous_of_mem_polySpace (hvmem a)
  have hP : ∑ a ∈ Λ k, ∫ x, dist a x ^ 2 * v a x ^ 2 ∂ν ≤ E * (dimPoly M k / k) := by
    have hRae : ∀ᵐ x : M ∂ν, ‖(x : Rn m)‖ ≤ R := by
      filter_upwards [mem_ae_iff.2 hν0] with x hx
      exact hR x hx
    have h1 := sum_integral_dist_sq_mul_div_sqrt_le hS hν0 hRae hVk (hK k) (Λ k)
      (w := fun a ↦ K k a a) (fun a ↦ (hK.diag_pos hμ k a).le) (D := max D 0) fun f hf ↦
        (hD k hk f hf).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (integral_nonneg fun x ↦ sq_nonneg _))
    have h2 := integral_dist_sq_mul_sq_le_div hk hVk hRae (hK k) hC2
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (le_max_right _ _)).trans_eq ?_)
    rw [hE]
    ring
  have htr := abs_sum_sub_integral_le (ν := ν) (Λ k) (v := v) (g := g) hf
    (fun a _ ↦ hmem _ (hvc a))
    (fun a ha ↦ hmem _ (continuous_of_mem_polySpace (hg a ha).1))
    (fun a _ ↦ hmem _ ((continuous_const.dist continuous_id).mul (hvc a))) le_rfl le_rfl
  have h1 : ∑ a ∈ Λ k, (∫ x, v a x * g a x ∂ν) * f a = ∑ a ∈ Λ k, f a :=
    Finset.sum_congr rfl fun a ha ↦ by rw [(hg a ha).2.2, one_mul]
  rw [h1] at htr
  rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.2 (hN k).le)]
  refine (mul_le_mul_of_nonneg_left htr (inv_nonneg.2 (hN k).le)).trans ?_
  rw [mul_left_comm, mul_comm √(E * C), mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ L.coe_nonneg
  exact inv_mul_sqrt_mul_le (hN k) (by positivity) hE0 hC0
    (Finset.sum_nonneg fun a _ ↦ integral_nonneg fun x ↦ sq_nonneg _) hP hQ

/-- Adding the main term and the error term of the transport estimate. -/
private theorem mul_abs_add_le {n x y L B P Q a b C k : ℝ} (hn : 0 ≤ n) (hx : |x| ≤ L * P)
    (hy : |y| ≤ 2 * B * Q) (hP : n * P ≤ a / √k) (hQ : n * Q ≤ b / √k) (ha : a ≤ C)
    (hb : 2 * b ≤ C) (hL : 0 ≤ L) (hB : 0 ≤ B) : n * |x + y| ≤ C * (L + B) / √k := by
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hx hy)) hn).trans ?_
  rw [mul_add, mul_left_comm, mul_left_comm n (2 * B)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hP hL)
    (mul_le_mul_of_nonneg_left hQ (by positivity))).trans ?_
  have h : L * a + 2 * B * b ≤ C * (L + B) := by
    linarith [mul_le_mul_of_nonneg_left ha hL, mul_le_mul_of_nonneg_left hb hB]
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right h (Real.sqrt_nonneg _))
  ring

/-- The estimate of the error term of a transport plan, for a bounded function. -/
private theorem abs_sum_integral_sub_mul_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (s : Finset X) {β g : X → X → ℝ} {f : X → ℝ} (hf : AEStronglyMeasurable f ν) {B : ℝ≥0}
    (hβ : ∀ a ∈ s, MemLp (β a) 2 ν)
    (hg : ∀ a ∈ s, MemLp (g a) 2 ν) (hfB : ∀ x, |f x| ≤ B) :
    |∑ a ∈ s, ∫ x, (f a - f x) * (β a x * g a x) ∂ν| ≤
      2 * B * √((∑ a ∈ s, ∫ x, β a x ^ 2 ∂ν) * ∑ a ∈ s, ∫ x, g a x ^ 2 ∂ν) := by
  have hfb : ∀ a x, |f a - f x| ≤ 2 * B := fun a x ↦ by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hfB a) (hfB x))
  have hu : ∀ a ∈ s, MemLp (fun x ↦ (f a - f x) * β a x) 2 ν := fun a ha ↦
    (hβ a ha).of_le_mul (c := 2 * B)
      ((aestronglyMeasurable_const.sub hf).mul (hβ a ha).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hfb a x) (norm_nonneg _))
  have hsq : ∑ a ∈ s, ∫ x, ((f a - f x) * β a x) ^ 2 ∂ν ≤
      (2 * B) ^ 2 * ∑ a ∈ s, ∫ x, β a x ^ 2 ∂ν := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    rw [← integral_const_mul]
    refine integral_mono (hu a ha).integrable_sq ((hβ a ha).integrable_sq.const_mul _) fun x ↦ ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right (sq_le_sq.2 ?_) (sq_nonneg _)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * B)]
    exact hfb a x
  simp only [← mul_assoc]
  refine (abs_sum_integral_mul_le s hu hg hsq le_rfl).trans_eq ?_
  rw [mul_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- The part of the normalized kernels of `V` which is orthogonal to the kernels of `W ≤ V` is
small: a Plancherel–Pólya inequality in `V` with constant `D` bounds the sum of the squares of its
norms by `D (dim V - dim W)`. -/
private theorem sum_integral_sq_kernel_sub_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {V W : Submodule ℝ (X → ℝ)} (hV : IsL2Space V ν) (hW : W ≤ V) {K K' : X → X → ℝ}
    (hK : IsKernel V ν K) (hK' : IsKernel W ν K') (s : Finset X) (hpos : ∀ a, 0 < K a a) {D : ℝ}
    (hD : ∀ f ∈ V, ∑ a ∈ s, f a ^ 2 / K a a ≤ D * ∫ x, f x ^ 2 ∂ν) :
    ∑ a ∈ s, ∫ x, (K a x / √(K a a) - K' a x / √(K a a)) ^ 2 ∂ν ≤
      D * (Module.finrank ℝ V - Module.finrank ℝ W) := by
  have hVW := hV.mono hW
  have := hV.finiteDimensional
  obtain ⟨e, he, heW⟩ := hV.exists_isONB_sum hW
  have hdiff : ∀ a, K a a - K' a a = ∑ w, e (Sum.inr w) a ^ 2 := fun a ↦ by
    rw [hK.eq_sum he, hK'.eq_sum heW, Fintype.sum_sum_type]
    simp only [Function.comp_apply, sq, add_sub_cancel_left]
  have hnorm : ∀ a, ∫ x, (K a x / √(K a a) - K' a x / √(K a a)) ^ 2 ∂ν =
      ∑ w, e (Sum.inr w) a ^ 2 / K a a := fun a ↦ by
    have h1 : ∫ x, K a x ^ 2 ∂ν = K a a := (hK.diag_eq a).symm
    have h2 : ∫ x, K' a x ^ 2 ∂ν = K' a a := (hK'.diag_eq a).symm
    have h3 : ∫ x, K a x * K' a x ∂ν = K' a a := hK.reproducing _ (hW (hK'.mem a)) a
    have h4 : (fun x ↦ (K a x / √(K a a) - K' a x / √(K a a)) ^ 2) = fun x ↦
        (K a a)⁻¹ * (K a x ^ 2 - 2 * (K a x * K' a x) + K' a x ^ 2) := by
      funext x
      rw [div_sub_div_same, div_pow, Real.sq_sqrt (hpos a).le]
      ring
    have i1 : Integrable (fun x ↦ K a x ^ 2) ν := (hV.memLp _ (hK.mem a)).integrable_sq
    have i2 : Integrable (fun x ↦ K' a x ^ 2) ν := (hVW.memLp _ (hK'.mem a)).integrable_sq
    have i3 := (hV.integrable_mul (hK.mem a) (hW (hK'.mem a))).const_mul 2
    have i4 : Integrable (fun x ↦ K a x ^ 2 - 2 * (K a x * K' a x)) ν := i1.sub i3
    rw [h4, integral_const_mul, integral_add i4 i2, integral_sub i1 i3, integral_const_mul,
      h1, h2, h3, ← Finset.sum_div, ← hdiff]
    ring
  have hw : ∀ w, ∑ a ∈ s, e (Sum.inr w) a ^ 2 / K a a ≤ D := fun w ↦ by
    refine (hD _ (he.mem _)).trans_eq ?_
    simp only [sq (e _ _)]
    rw [he.integral_mul, ite_eq_left rfl, mul_one]
  have hle : Module.finrank ℝ W ≤ Module.finrank ℝ V := Submodule.finrank_mono hW
  simp only [hnorm]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun w _ ↦ hw w).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm,
    Nat.cast_sub hle]

/-- The off-diagonal estimate in degree `k - 1`, in terms of `N_k / k`. -/
private theorem integral_dist_sq_mul_sq_le_half {ν : Measure M} [IsFiniteMeasure ν] {j k : ℕ}
    (hk : 2 ≤ k) (hj : k = j + 1) (hV : IsL2Space (polySpace M j) ν) {R : ℝ}
    (hR : ∀ᵐ x : M ∂ν, ‖(x : Rn m)‖ ≤ R) {K : M → M → ℝ} (hK : IsKernel (polySpace M j) ν K)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i : ℕ, (dimPoly M (i + 1) : ℝ) - dimPoly M i ≤
      C * (dimPoly M (i + 1) / (i + 1))) :
    ∫ x, ∫ y, dist x y ^ 2 * K x y ^ 2 ∂ν ∂ν ≤ 4 * m * R ^ 2 * C * (dimPoly M k / k) := by
  refine (integral_dist_sq_mul_sq_le_div (k := j) (by lia) hV hR hK hC).trans ?_
  have h : (dimPoly M j : ℝ) / j ≤ 2 * (dimPoly M k / k) := by
    rw [← mul_div_assoc,
      div_le_div_iff₀ (by exact_mod_cast (show 0 < j by lia))
        (by exact_mod_cast (show 0 < k by lia))]
    have h5 : (dimPoly M j : ℝ) ≤ dimPoly M k := by
      exact_mod_cast dimPoly_mono (M := M) (show j ≤ k by lia)
    have h6 : (k : ℝ) ≤ 2 * j := by exact_mod_cast (show k ≤ 2 * j by lia)
    refine (mul_le_mul h5 h6 (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq ?_
    ring
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hC0)
    (by positivity)).trans_eq ?_
  ring

/-- Splitting of the error term of a transport plan `v g ν` with total masses `1`, along a
decomposition `v = α + β` of its first factor. -/
private theorem sum_sub_integral_split {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (s : Finset X) {v α β g : X → X → ℝ} {f : X → ℝ} {B : ℝ} (hf : AEStronglyMeasurable f ν)
    (hfB : ∀ x, |f x| ≤ B) (hv : ∀ a x, v a x = α a x + β a x)
    (hαg : ∀ a ∈ s, Integrable (fun x ↦ α a x * g a x) ν)
    (hβg : ∀ a ∈ s, Integrable (fun x ↦ β a x * g a x) ν)
    (h1 : ∀ a ∈ s, ∫ x, v a x * g a x ∂ν = 1) :
    ∑ a ∈ s, f a - ∫ x, f x * ∑ a ∈ s, v a x * g a x ∂ν =
      (∑ a ∈ s, (∫ x, α a x * g a x ∂ν) * f a - ∫ x, f x * ∑ a ∈ s, α a x * g a x ∂ν) +
        ∑ a ∈ s, ∫ x, (f a - f x) * (β a x * g a x) ∂ν := by
  have hfi : ∀ h : X → ℝ, Integrable h ν → Integrable (fun x ↦ f x * h x) ν := fun h hh ↦
    hh.bdd_mul (c := B) hf (ae_of_all _ hfB)
  have hvg : ∀ a ∈ s, Integrable (fun x ↦ v a x * g a x) ν := fun a ha ↦ by
    simp only [hv, add_mul]
    exact (hαg a ha).add (hβg a ha)
  have key : ∀ a ∈ s, f a - ∫ x, f x * (v a x * g a x) ∂ν =
      (∫ x, α a x * g a x ∂ν) * f a - ∫ x, f x * (α a x * g a x) ∂ν +
        ∫ x, (f a - f x) * (β a x * g a x) ∂ν := fun a ha ↦ by
    have h2 : ∫ x, (f a - f x) * (β a x * g a x) ∂ν =
        f a * ∫ x, β a x * g a x ∂ν - ∫ x, f x * (β a x * g a x) ∂ν := by
      rw [← integral_const_mul, ← integral_sub ((hβg a ha).const_mul _) (hfi _ (hβg a ha))]
      simp only [sub_mul]
    have h3 : ∫ x, α a x * g a x ∂ν + ∫ x, β a x * g a x ∂ν = 1 := by
      rw [← integral_add (hαg a ha) (hβg a ha), ← h1 a ha]
      simp only [hv, add_mul]
    have h4 : ∫ x, f x * (α a x * g a x) ∂ν + ∫ x, f x * (β a x * g a x) ∂ν =
        ∫ x, f x * (v a x * g a x) ∂ν := by
      rw [← integral_add (hfi _ (hαg a ha)) (hfi _ (hβg a ha))]
      simp only [hv, add_mul, mul_add]
    rw [h2]
    linear_combination -(f a) * h3 + h4
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun a ha ↦ hfi _ (hvg a ha),
    integral_finsetSum _ fun a ha ↦ hfi _ (hαg a ha), ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl key

/-- The same estimate for every weighted measure, for bounded Lipschitz functions. -/
theorem IsInterpolating.exists_abs_le (hμ : IsWeightedMeasure M μ φ)
    (hK : IsPolyKernel M μ φ K) (hΛ : IsInterpolating M μ φ K Λ) :
    ∃ C : ℝ, ∀ k : ℕ, 2 ≤ k → ∃ κ : M → ℝ, (∀ x, 0 ≤ κ x ∧ κ x ≤ K k x x) ∧
      Integrable κ (weightedMeasure μ φ k) ∧ ∀ (f : M → ℝ) (L B : ℝ≥0), LipschitzWith L f →
        (∀ x, |f x| ≤ B) →
        |(dimPoly M k : ℝ)⁻¹ * ∑ a ∈ Λ k, f a -
            (dimPoly M k : ℝ)⁻¹ * ∫ x, f x * κ x ∂weightedMeasure μ φ k| ≤ C * (L + B) / √k := by
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨0, fun k _ ↦ ⟨0, fun x ↦ (hM.false x).elim, integrable_zero _ _ _,
      fun f L B _ _ ↦ ?_⟩⟩
    simp [Finset.eq_empty_of_isEmpty (Λ k), integral_of_isEmpty]
  have hne : M.Nonempty := nonempty_coe_sort.1 hM
  obtain ⟨S, hS, hS0, ⟨R, hR⟩, _⟩ := hμ.exists_isCompact_bounds
  obtain ⟨C, hC0, hdual⟩ := hΛ.exists_dual hμ hK
  obtain ⟨D, hD0, hD⟩ := hΛ.exists_sum_le hμ hK
  obtain ⟨C2, hC2pos, hC2⟩ := exists_dimPoly_succ_sub_le M
  have hN : ∀ k, (0 : ℝ) < dimPoly M k := fun k ↦ by exact_mod_cast dimPoly_pos hne k
  set E1 : ℝ := D * C2 with hE1
  set E3 : ℝ := D * (4 * m * R ^ 2 * C2) with hE3
  have hE10 : 0 ≤ E1 := by positivity
  have hE30 : 0 ≤ E3 := by positivity
  set C' : ℝ := max √(E3 * C) (2 * √(E1 * C))
  refine ⟨C', fun k hk2 ↦ ?_⟩
  obtain ⟨hk, j, hj⟩ : 1 ≤ k ∧ ∃ j, k = j + 1 := ⟨by lia, k - 1, by lia⟩
  have := hμ.isFiniteMeasure_weightedMeasure k
  set ν := weightedMeasure μ φ k
  have hν0 : ν Sᶜ = 0 := weightedMeasure_compl_eq_zero hS0 k
  have hRae : ∀ᵐ x : M ∂ν, ‖(x : Rn m)‖ ≤ R := by
    filter_upwards [mem_ae_iff.2 hν0] with x hx
    exact hR x hx
  have hVk := hμ.isL2Space k k
  have hVj := hμ.isL2Space j k
  have hjk : polySpace M j ≤ polySpace M k := polySpace_mono (by lia)
  obtain ⟨K', hK'⟩ := exists_isKernel hVj
  obtain ⟨g, hg, hQ, hκ⟩ := hdual k hk
  set v : M → M → ℝ := fun a x ↦ K k a x / √(K k a a)
  set α : M → M → ℝ := fun a x ↦ K' a x / √(K k a a)
  set β : M → M → ℝ := fun a x ↦ v a x - α a x
  have hvmem : ∀ a, v a ∈ polySpace M k := fun a ↦ (hK k).div_const_mem a _
  have hαmem : ∀ a, α a ∈ polySpace M k := fun a ↦ hjk (hK'.div_const_mem a _)
  have hβmem : ∀ a, β a ∈ polySpace M k := fun a ↦ (polySpace M k).sub_mem (hvmem a) (hαmem a)
  have hint : Integrable (fun x ↦ ∑ a ∈ Λ k, v a x * g a x) ν :=
    integrable_finsetSum _ fun a ha ↦ hVk.integrable_mul (hvmem a) (hg a ha).1
  refine ⟨fun x ↦ ∑ a ∈ Λ k, v a x * g a x, hκ, hint, fun f L B hf hfB ↦ ?_⟩
  have hmem : ∀ h : M → ℝ, Continuous h → MemLp h 2 ν := fun h hh ↦
    memLp_of_continuous_of_compl hS hν0 hh 2
  have hfm : AEStronglyMeasurable f ν := hf.continuous.aestronglyMeasurable
  -- the increments of the dimension
  have hNk : (dimPoly M k : ℝ) - dimPoly M j ≤ C2 * (dimPoly M k / k) := by
    have h := hC2 j
    rw [hj]
    exact_mod_cast h
  -- the part of the kernels which is orthogonal to `H_{k-1}`
  have hP : ∑ a ∈ Λ k, ∫ x, β a x ^ 2 ∂ν ≤ E1 * (dimPoly M k / k) := by
    refine (sum_integral_sq_kernel_sub_le hVk hjk (hK k) hK' (Λ k)
      (fun a ↦ hK.diag_pos hμ k a) (hD k hk)).trans ?_
    rw [hE1, mul_assoc]
    exact mul_le_mul_of_nonneg_left hNk hD0.le
  -- the first marginal of the main part
  have hA : ∑ a ∈ Λ k, ∫ x, dist a x ^ 2 * α a x ^ 2 ∂ν ≤ E3 * (dimPoly M k / k) := by
    have h1 := sum_integral_dist_sq_mul_div_sqrt_le hS hν0 hRae hVj hK' (Λ k)
      (w := fun a ↦ K k a a) (fun a ↦ (hK.diag_pos hμ k a).le) (D := D) (hj ▸ hD k hk)
    have h2 := integral_dist_sq_mul_sq_le_half (show 2 ≤ k by lia) hj hVj hRae hK' hC2pos.le hC2
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 hD0.le).trans_eq ?_)
    rw [hE3]
    ring
  have hαc : ∀ a, Continuous (α a) := fun a ↦ continuous_of_mem_polySpace (hαmem a)
  have htr := abs_sum_sub_integral_le (ν := ν) (Λ k) (v := α) (g := g) hf
    (fun a _ ↦ hmem _ (hαc a))
    (fun a ha ↦ hmem _ (continuous_of_mem_polySpace (hg a ha).1))
    (fun a _ ↦ hmem _ ((continuous_const.dist continuous_id).mul (hαc a))) le_rfl le_rfl
  -- the error term
  set err : M → ℝ := fun a ↦ ∫ x, (f a - f x) * (β a x * g a x) ∂ν
  have herrsum : |∑ a ∈ Λ k, err a| ≤
      2 * B * √((∑ a ∈ Λ k, ∫ x, β a x ^ 2 ∂ν) * ∑ a ∈ Λ k, ∫ x, g a x ^ 2 ∂ν) :=
    abs_sum_integral_sub_mul_le (Λ k) hfm (fun a _ ↦ hVk.memLp _ (hβmem a))
      (fun a ha ↦ hVk.memLp _ (hg a ha).1) hfB
  -- the splitting
  have hsplit : ∑ a ∈ Λ k, f a - ∫ x, f x * ∑ a ∈ Λ k, v a x * g a x ∂ν =
      (∑ a ∈ Λ k, (∫ x, α a x * g a x ∂ν) * f a - ∫ x, f x * ∑ a ∈ Λ k, α a x * g a x ∂ν) +
        ∑ a ∈ Λ k, err a :=
    sum_sub_integral_split (Λ k) hfm hfB (fun a x ↦ (add_sub_cancel _ _).symm)
      (fun a ha ↦ hVk.integrable_mul (hαmem a) (hg a ha).1)
      (fun a ha ↦ hVk.integrable_mul (hβmem a) (hg a ha).1) (fun a ha ↦ (hg a ha).2.2)
  have h1 : (dimPoly M k : ℝ)⁻¹ *
      √((∑ a ∈ Λ k, ∫ x, dist a x ^ 2 * α a x ^ 2 ∂ν) * ∑ a ∈ Λ k, ∫ x, g a x ^ 2 ∂ν) ≤
      √(E3 * C) / √k :=
    inv_mul_sqrt_mul_le (hN k) (by positivity) hE30 hC0
      (Finset.sum_nonneg fun a _ ↦ integral_nonneg fun x ↦ sq_nonneg _) hA hQ
  have h2 : (dimPoly M k : ℝ)⁻¹ *
      √((∑ a ∈ Λ k, ∫ x, β a x ^ 2 ∂ν) * ∑ a ∈ Λ k, ∫ x, g a x ^ 2 ∂ν) ≤
      √(E1 * C) / √k :=
    inv_mul_sqrt_mul_le (hN k) (by positivity) hE10 hC0
      (Finset.sum_nonneg fun a _ ↦ integral_nonneg fun x ↦ sq_nonneg _) hP hQ
  rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.2 (hN k).le), hsplit]
  exact mul_abs_add_le (inv_nonneg.2 (hN k).le) htr herrsum h1 h2
    (le_max_left _ _) (le_max_right _ _) L.coe_nonneg B.coe_nonneg

/-- **Theorem 5**, for a weak limit of the Bergman measures, from the estimate of the transport
plan. -/
theorem limsupLE_of_abs_le (hM : IsClosed M) (hμ : IsWeightedMeasure M μ φ)
    (hK : IsPolyKernel M μ φ K) {C : ℝ}
    (h : ∀ k : ℕ, 2 ≤ k → ∃ κ : M → ℝ, (∀ x, 0 ≤ κ x ∧ κ x ≤ K k x x) ∧
      Integrable κ (weightedMeasure μ φ k) ∧ ∀ (f : M → ℝ) (L B : ℝ≥0), LipschitzWith L f →
        (∀ x, |f x| ≤ B) →
        |(dimPoly M k : ℝ)⁻¹ * ∑ a ∈ Λ k, f a -
            (dimPoly M k : ℝ)⁻¹ * ∫ x, f x * κ x ∂weightedMeasure μ φ k| ≤ C * (L + B) / √k)
    {μeq : Measure M} [IsProbabilityMeasure μeq] (hlim : BergmanConvergence M μ φ K μeq) :
    LimsupLE (fun k ↦ countingMeasure (dimPoly M k) (Λ k)) μeq := by
  have hne : M.Nonempty := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μeq
    exact ⟨x, x.property⟩
  have : ProperSpace M := ProperSpace.of_isClosed hM
  have hN : ∀ k, (0 : ℝ) < dimPoly M k := fun k ↦ by exact_mod_cast dimPoly_pos hne k
  refine limsupLE_of_lipschitz fun f ⟨L, hL⟩ ⟨B, hfB⟩ ↦ ?_
  set g : M → ℝ := fun x ↦ (f x : ℝ) with hg
  have hgL : LipschitzWith L g :=
    LipschitzWith.of_dist_le_mul hL.dist_le_mul
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦ (f x).coe_nonneg
  have hgB : ∀ x, |g x| ≤ B := fun x ↦ by
    rw [abs_of_nonneg (hg0 x)]
    exact NNReal.coe_le_coe.2 (hfB x)
  have hgi : Integrable g μeq :=
    Integrable.of_bound hgL.continuous.aestronglyMeasurable (B : ℝ) (ae_of_all _ hgB)
  -- the cut-off
  have : LocallyCompactSpace M := inferInstance
  obtain ⟨S, hSc, hS0, _⟩ := hμ.exists_isCompact_bounds
  obtain ⟨η, hηS, -, hηs, hη01⟩ :=
    exists_continuous_one_zero_of_isCompact hSc isClosed_empty (disjoint_empty S)
  have hη0 : ∀ x, 0 ≤ η x := fun x ↦ (hη01 x).1
  have hη1 : ∀ x, η x ≤ 1 := fun x ↦ (hη01 x).2
  have hηc : Continuous η := η.continuous
  set u : M → ℝ := fun x ↦ g x * η x with hu
  have huc : Continuous u := hgL.continuous.mul hηc
  have hus : HasCompactSupport u := hηs.mul_left
  set t : ℕ → ℝ := fun k ↦
    (dimPoly M k : ℝ)⁻¹ * ∫ x, u x * K k x x ∂weightedMeasure μ φ k with ht
  set r : ℕ → ℝ := fun k ↦ t k + max C 0 * (L + B) / √k
  have hrlim : Tendsto r atTop (𝓝 (∫ x, u x ∂μeq)) := by
    have h2 : Tendsto (fun k : ℕ ↦ max C 0 * (L + B) / √k) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
    have := (hlim u huc hus).add h2
    rw [add_zero] at this
    exact this
  have hle : ∀ k, 2 ≤ k →
      ∫⁻ x, f x ∂countingMeasure (dimPoly M k) (Λ k) ≤ ENNReal.ofReal (r k) := by
    intro k hk
    have hF : ∫⁻ x, f x ∂countingMeasure (dimPoly M k) (Λ k) =
        ENNReal.ofReal ((dimPoly M k : ℝ)⁻¹ * ∑ a ∈ Λ k, g a) :=
      lintegral_countingMeasure_ofReal (dimPoly_pos hne _) _ f
    rw [hF]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨κ, hκ, hκi, hest⟩ := h k hk
    have := hμ.isFiniteMeasure_weightedMeasure k
    set ν := weightedMeasure μ φ k
    have hν0 : ν Sᶜ = 0 := weightedMeasure_compl_eq_zero hS0 k
    have h1 := (abs_le.1 (hest g L B hgL hgB)).2
    have h2 : C * (L + B) / √k ≤ max C 0 * (L + B) / √k := by
      gcongr
      exact le_max_left _ _
    have h3 : ∫ x, g x * κ x ∂ν ≤ ∫ x, u x * K k x x ∂ν := by
      have hi : Integrable (fun x ↦ u x * K k x x) ν :=
        ((hK k).integrable_diag (hμ.isL2Space k k)).bdd_mul (c := B)
          huc.aestronglyMeasurable (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, hu, abs_mul, abs_of_nonneg (hη0 x)]
            exact (mul_le_of_le_one_right (abs_nonneg _) (hη1 x)).trans (hgB x))
      refine integral_mono_ae (hκi.bdd_mul (c := B) hgL.continuous.aestronglyMeasurable
        (ae_of_all _ hgB)) hi ?_
      filter_upwards [mem_ae_iff.2 hν0] with x hx
      simp only [hu, hηS hx, Pi.one_apply, mul_one]
      exact mul_le_mul_of_nonneg_left (hκ x).2 (hg0 x)
    have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 (hN k).le)
    simp only [r, ht]
    linarith
  calc limsup (fun k ↦ ∫⁻ x, f x ∂countingMeasure (dimPoly M k) (Λ k)) atTop
      ≤ limsup (fun k ↦ ENNReal.ofReal (r k)) atTop :=
        limsup_le_limsup ((eventually_ge_atTop 2).mono hle)
    _ = ENNReal.ofReal (∫ x, u x ∂μeq) := (ENNReal.tendsto_ofReal hrlim).limsup_eq
    _ ≤ ENNReal.ofReal (∫ x, g x ∂μeq) := by
        refine ENNReal.ofReal_le_ofReal (integral_mono
          (huc.integrable_of_hasCompactSupport hus) hgi fun x ↦ ?_)
        exact mul_le_of_le_one_right (hg0 x) (hη1 x)
    _ = ∫⁻ x, f x ∂μeq := by
        rw [ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0)]
        simp only [hg, ENNReal.ofReal_coe_nnreal]

end RealSampling
