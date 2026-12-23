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

Theorem 5 of the paper: the proof of the paper, from the Plancherel–Pólya inequality in degree `k
+ 1`, and a version for all weighted measures. See `blueprint/M05_Interpolation.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m : ℕ} {M : Set (Rn m)} {μ : Measure M} {φ : M → ℝ} {K : ℕ → M → M → ℝ}
  {Λ : ℕ → Finset M}

theorem IsInterpolating.card_le (hμ : IsWeightedMeasure M μ φ)
    (hΛ : IsInterpolating M μ φ K Λ) (hK : IsPolyKernel M μ φ K) {k : ℕ} (hk : 1 ≤ k) :
    (Λ k).card ≤ dimPoly M k := by
  obtain ⟨C, hC, h⟩ := hΛ
  have hV := hμ.isL2Space k k
  have := hV.finiteDimensional
  set v : M → M → ℝ := fun a x ↦ K k a x / √(K k a a) with hv
  have hvmem : ∀ a, v a ∈ polySpace M k := fun a ↦ by
    have : v a = (√(K k a a))⁻¹ • K k a := by
      funext x
      simp [hv, div_eq_inv_mul]
    rw [this]
    exact Submodule.smul_mem _ _ ((hK k).mem a)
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
  have hvmem : ∀ a, v a ∈ polySpace M k := fun a ↦ by
    have : v a = (√(K k a a))⁻¹ • K k a := by
      funext x
      simp [hv, div_eq_inv_mul]
    rw [this]
    exact Submodule.smul_mem _ _ ((hK k).mem a)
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
      ∀ x, 0 ≤ ∑ a ∈ Λ k, K k a x / √(K k a a) * g a x ∧
        ∑ a ∈ Λ k, K k a x / √(K k a a) * g a x ≤ K k x x := by
  classical
  obtain ⟨C, hC, h⟩ := hΛ
  refine ⟨C, hC.le, fun k hk ↦ ?_⟩
  have hV := hμ.isL2Space k k
  set ν := weightedMeasure μ φ k
  set v : M → M → ℝ := fun a x ↦ K k a x / √(K k a a) with hv
  have hvmem : ∀ a, v a ∈ polySpace M k := fun a ↦ by
    have : v a = (√(K k a a))⁻¹ • K k a := by
      funext x
      simp [hv, div_eq_inv_mul]
    rw [this]
    exact Submodule.smul_mem _ _ ((hK k).mem a)
  obtain ⟨g, hg⟩ := hV.exists_dual_basis (Λ k) (fun a _ ↦ hvmem a) (inv_pos.2 hC)
    fun c ↦ (h k hk c).1
  set W := Submodule.span ℝ (v '' (Λ k : Set M))
  have hWV : W ≤ polySpace M k := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, _, rfl⟩
    exact hvmem a
  refine ⟨g, fun a ha ↦ ⟨hWV (hg a ha).1, ?_, ?_⟩, fun x ↦ ?_⟩
  · simpa only [inv_inv] using (hg a ha).2.1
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
  obtain ⟨g, hg, hκ⟩ := hdual k hk
  set v : M → M → ℝ := fun a x ↦ K k a x / √(K k a a) with hv
  have hvmem : ∀ a, v a ∈ polySpace M k := fun a ↦ by
    have : v a = (√(K k a a))⁻¹ • K k a := by
      funext x
      simp [hv, div_eq_inv_mul]
    rw [this]
    exact Submodule.smul_mem _ _ ((hK k).mem a)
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
    have h1 := sum_integral_dist_sq_mul_le hS hν0 hRae hVk (hK k) (Λ k)
      (fun a ↦ (K k a a)⁻¹) (D := max D 0) fun f hf ↦ by
        simp only [← div_eq_mul_inv]
        refine (hD k hk f hf).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
        exact integral_nonneg fun x ↦ sq_nonneg _
    have h2 : ∫ x, ∫ y, dist x y ^ 2 * K k x y ^ 2 ∂ν ∂ν ≤
        2 * m * R ^ 2 * (C2 * (dimPoly M k / k)) := by
      obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by lia⟩
      refine (integral_dist_sq_mul_sq_le hVk hRae (hK (i + 1))).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact_mod_cast hC2 i
    have h3 : ∀ a x, dist a x ^ 2 * v a x ^ 2 =
        dist a x ^ 2 * K k a x ^ 2 * (K k a a)⁻¹ := fun a x ↦ by
      simp only [hv, div_pow, Real.sq_sqrt (hK.diag_pos hμ k a).le]
      ring
    simp only [h3]
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (le_max_right _ _)).trans_eq ?_)
    rw [hE]
    ring
  have hQ : ∑ a ∈ Λ k, ∫ x, g a x ^ 2 ∂ν ≤ C * dimPoly M k := by
    refine (Finset.sum_le_sum fun a ha ↦ (hg a ha).2.1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hΛ.card_le hμ hK hk) hC0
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

/-- The estimate of the error term of a transport plan, for a bounded function. -/
private theorem abs_sum_integral_sub_mul_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (s : Finset X) {β g : X → X → ℝ} {f : X → ℝ} {B : ℝ≥0} (hβ : ∀ a ∈ s, MemLp (β a) 2 ν)
    (hg : ∀ a ∈ s, MemLp (g a) 2 ν) (hfB : ∀ x, |f x| ≤ B) :
    |∑ a ∈ s, ∫ x, (f a - f x) * (β a x * g a x) ∂ν| ≤
      2 * B * √((∑ a ∈ s, ∫ x, β a x ^ 2 ∂ν) * ∑ a ∈ s, ∫ x, g a x ^ 2 ∂ν) := by
  have hle : ∀ a ∈ s, |∫ x, (f a - f x) * (β a x * g a x) ∂ν| ≤
      2 * B * (√(∫ x, β a x ^ 2 ∂ν) * √(∫ x, g a x ^ 2 ∂ν)) := fun a ha ↦ by
    have h2 : ENNReal.ofReal 2 = 2 := by norm_num
    have hp : MemLp (fun x ↦ |β a x|) (ENNReal.ofReal 2) ν := by
      rw [h2]
      exact (hβ a ha).abs
    have hq : MemLp (fun x ↦ |g a x|) (ENNReal.ofReal 2) ν := by
      rw [h2]
      exact (hg a ha).abs
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all _ fun x ↦ abs_nonneg _) (ae_of_all _ fun x ↦ abs_nonneg _) hp hq
    simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at hcs
    have hi : Integrable (fun x ↦ |β a x| * |g a x|) ν :=
      (hβ a ha).abs.integrable_mul (hg a ha).abs
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hi.const_mul (2 * B)) (ae_of_all _ fun x ↦ ?_)).trans ?_
    · rw [norm_mul, norm_mul (β a x), Real.norm_eq_abs (β a x), Real.norm_eq_abs (g a x)]
      refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (by positivity)
      rw [two_mul]
      exact add_le_add (hfB a) (hfB x)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hcs (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hle).trans ?_)
  rw [← Finset.mul_sum, Real.sqrt_mul
    (Finset.sum_nonneg fun a _ ↦ integral_nonneg fun x ↦ sq_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s
    (fun a ↦ √(∫ x, β a x ^ 2 ∂ν)) (fun a ↦ √(∫ x, g a x ^ 2 ∂ν))
  rwa [Finset.sum_congr rfl fun a _ ↦
      Real.sq_sqrt (integral_nonneg (μ := ν) fun x ↦ sq_nonneg (β a x)),
    Finset.sum_congr rfl fun a _ ↦
      Real.sq_sqrt (integral_nonneg (μ := ν) fun x ↦ sq_nonneg (g a x))] at hcs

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
  set C' : ℝ := max √(E3 * C) (2 * √(E1 * C)) with hC'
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
  obtain ⟨g, hg, hκ⟩ := hdual k hk
  set v : M → M → ℝ := fun a x ↦ K k a x / √(K k a a) with hv
  set α : M → M → ℝ := fun a x ↦ K' a x / √(K k a a) with hα
  set β : M → M → ℝ := fun a x ↦ v a x - α a x with hβ
  have hsmul : ∀ (a : M) (h : M → ℝ), (fun x ↦ h x / √(K k a a)) = (√(K k a a))⁻¹ • h :=
    fun a h ↦ by
      funext x
      simp [div_eq_inv_mul]
  have hvmem : ∀ a, v a ∈ polySpace M k := fun a ↦ by
    have : v a = (√(K k a a))⁻¹ • K k a := hsmul a (K k a)
    rw [this]
    exact Submodule.smul_mem _ _ ((hK k).mem a)
  have hαmem : ∀ a, α a ∈ polySpace M k := fun a ↦ by
    have : α a = (√(K k a a))⁻¹ • K' a := hsmul a (K' a)
    rw [this]
    exact Submodule.smul_mem _ _ (hjk (hK'.mem a))
  have hβmem : ∀ a, β a ∈ polySpace M k := fun a ↦ (polySpace M k).sub_mem (hvmem a) (hαmem a)
  have hint : Integrable (fun x ↦ ∑ a ∈ Λ k, v a x * g a x) ν :=
    integrable_finsetSum _ fun a ha ↦ hVk.integrable_mul (hvmem a) (hg a ha).1
  refine ⟨fun x ↦ ∑ a ∈ Λ k, v a x * g a x, hκ, hint, fun f L B hf hfB ↦ ?_⟩
  have hmem : ∀ h : M → ℝ, Continuous h → MemLp h 2 ν := fun h hh ↦
    memLp_of_continuous_of_compl hS hν0 hh 2
  have hfm : AEStronglyMeasurable f ν := hf.continuous.aestronglyMeasurable
  have hsq : ∀ a, √(K k a a) ^ 2 = K k a a := fun a ↦ Real.sq_sqrt (hK.diag_pos hμ k a).le
  -- the increments of the dimension
  have hNk : (dimPoly M k : ℝ) - dimPoly M j ≤ C2 * (dimPoly M k / k) := by
    have h := hC2 j
    rw [hj]
    exact_mod_cast h
  -- the part of the kernels which is orthogonal to `H_{k-1}`
  have hP : ∑ a ∈ Λ k, ∫ x, β a x ^ 2 ∂ν ≤ E1 * (dimPoly M k / k) := by
    obtain ⟨e, he, heW⟩ := hVk.exists_isONB_sum hjk
    have hdiff : ∀ a, K k a a - K' a a =
        ∑ w, e (Sum.inr w) a ^ 2 := fun a ↦ by
      rw [(hK k).eq_sum he, hK'.eq_sum heW, Fintype.sum_sum_type]
      simp only [Function.comp_apply, sq, add_sub_cancel_left]
    have hnorm : ∀ a, ∫ x, β a x ^ 2 ∂ν = ∑ w, e (Sum.inr w) a ^ 2 / K k a a := fun a ↦ by
      have h1 : ∫ x, K k a x ^ 2 ∂ν = K k a a := ((hK k).diag_eq a).symm
      have h2 : ∫ x, K' a x ^ 2 ∂ν = K' a a := (hK'.diag_eq a).symm
      have h3 : ∫ x, K k a x * K' a x ∂ν = K' a a :=
        (hK k).reproducing _ (hjk (hK'.mem a)) a
      have h4 : (fun x ↦ β a x ^ 2) = fun x ↦
          (K k a a)⁻¹ * (K k a x ^ 2 - 2 * (K k a x * K' a x) + K' a x ^ 2) := by
        funext x
        simp only [hβ, hv, hα, div_sub_div_same, div_pow, hsq]
        ring
      have i1 : Integrable (fun x ↦ K k a x ^ 2) ν := (hVk.memLp _ ((hK k).mem a)).integrable_sq
      have i2 : Integrable (fun x ↦ K' a x ^ 2) ν := (hVj.memLp _ (hK'.mem a)).integrable_sq
      have i3 := (hVk.integrable_mul ((hK k).mem a) (hjk (hK'.mem a))).const_mul 2
      have i4 : Integrable (fun x ↦ K k a x ^ 2 - 2 * (K k a x * K' a x)) ν := i1.sub i3
      rw [h4, integral_const_mul, integral_add i4 i2, integral_sub i1 i3, integral_const_mul,
        h1, h2, h3, ← Finset.sum_div, ← hdiff]
      ring
    have hw : ∀ w, ∑ a ∈ Λ k, e (Sum.inr w) a ^ 2 / K k a a ≤ D := fun w ↦ by
      refine (hD k hk _ (he.mem _)).trans_eq ?_
      simp only [sq (e _ _)]
      rw [he.integral_mul, ite_eq_left rfl, mul_one]
    have := hVk.finiteDimensional
    have hle : Module.finrank ℝ (polySpace M j) ≤ Module.finrank ℝ (polySpace M k) :=
      Submodule.finrank_mono hjk
    simp only [hnorm]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun w _ ↦ hw w).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm, hE1,
      mul_assoc, Nat.cast_sub hle]
    exact mul_le_mul_of_nonneg_left hNk hD0.le
  have hQ : ∑ a ∈ Λ k, ∫ x, g a x ^ 2 ∂ν ≤ C * dimPoly M k := by
    refine (Finset.sum_le_sum fun a ha ↦ (hg a ha).2.1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hΛ.card_le hμ hK hk) hC0
  -- the first marginal of the main part
  have hA : ∑ a ∈ Λ k, ∫ x, dist a x ^ 2 * α a x ^ 2 ∂ν ≤ E3 * (dimPoly M k / k) := by
    have h1 := sum_integral_dist_sq_mul_le hS hν0 hRae hVj hK' (Λ k)
      (fun a ↦ (K k a a)⁻¹) (D := D) fun h hh ↦ by
        simp only [← div_eq_mul_inv]
        rw [← hj] at hh
        exact hD k hk h hh
    have h2 : ∫ x, ∫ y, dist x y ^ 2 * K' x y ^ 2 ∂ν ∂ν ≤
        4 * m * R ^ 2 * C2 * (dimPoly M k / k) := by
      obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by lia⟩
      subst hi
      refine (integral_dist_sq_mul_sq_le hVj hRae hK').trans ?_
      have h3 : (dimPoly M (i + 1) : ℝ) - dimPoly M i ≤
          C2 * (dimPoly M (i + 1) / (i + 1 : ℕ)) := by exact_mod_cast hC2 i
      have h4 : (dimPoly M (i + 1) : ℝ) / (i + 1 : ℕ) ≤ 2 * (dimPoly M k / k) := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by exact_mod_cast hk)]
        have h5 : (dimPoly M (i + 1) : ℝ) ≤ dimPoly M k := by
          exact_mod_cast dimPoly_mono (M := M) (show i + 1 ≤ k by lia)
        have h6 : (k : ℝ) ≤ 2 * (i + 1 : ℕ) := by exact_mod_cast (show k ≤ 2 * (i + 1) by lia)
        refine (mul_le_mul h5 h6 (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq ?_
        ring
      refine (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 hC2pos.le))
        (by positivity)).trans_eq ?_
      ring
    have h3 : ∀ a x, dist a x ^ 2 * α a x ^ 2 =
        dist a x ^ 2 * K' a x ^ 2 * (K k a a)⁻¹ := fun a x ↦ by
      simp only [hα, div_pow, hsq]
      ring
    simp only [h3]
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 hD0.le).trans_eq ?_)
    rw [hE3]
    ring
  have hαc : ∀ a, Continuous (α a) := fun a ↦ continuous_of_mem_polySpace (hαmem a)
  have htr := abs_sum_sub_integral_le (ν := ν) (Λ k) (v := α) (g := g) hf
    (fun a _ ↦ hmem _ (hαc a))
    (fun a ha ↦ hmem _ (continuous_of_mem_polySpace (hg a ha).1))
    (fun a _ ↦ hmem _ ((continuous_const.dist continuous_id).mul (hαc a))) le_rfl le_rfl
  -- the error term
  set err : M → ℝ := fun a ↦ ∫ x, (f a - f x) * (β a x * g a x) ∂ν with herr
  have herrsum : |∑ a ∈ Λ k, err a| ≤
      2 * B * √((∑ a ∈ Λ k, ∫ x, β a x ^ 2 ∂ν) * ∑ a ∈ Λ k, ∫ x, g a x ^ 2 ∂ν) :=
    abs_sum_integral_sub_mul_le (Λ k) (fun a _ ↦ hVk.memLp _ (hβmem a))
      (fun a ha ↦ hVk.memLp _ (hg a ha).1) hfB
  -- the splitting
  have hsplit : ∑ a ∈ Λ k, f a - ∫ x, f x * ∑ a ∈ Λ k, v a x * g a x ∂ν =
      (∑ a ∈ Λ k, (∫ x, α a x * g a x ∂ν) * f a - ∫ x, f x * ∑ a ∈ Λ k, α a x * g a x ∂ν) +
        ∑ a ∈ Λ k, err a := by
    have hfi : ∀ h : M → ℝ, Integrable h ν → Integrable (fun x ↦ f x * h x) ν := fun h hh ↦
      hh.bdd_mul (c := B) hfm (ae_of_all _ hfB)
    have hαg : ∀ a ∈ Λ k, Integrable (fun x ↦ α a x * g a x) ν := fun a ha ↦
      hVk.integrable_mul (hαmem a) (hg a ha).1
    have hβg : ∀ a ∈ Λ k, Integrable (fun x ↦ β a x * g a x) ν := fun a ha ↦
      hVk.integrable_mul (hβmem a) (hg a ha).1
    have hvg : ∀ a ∈ Λ k, Integrable (fun x ↦ v a x * g a x) ν := fun a ha ↦
      hVk.integrable_mul (hvmem a) (hg a ha).1
    have h1 : ∀ a ∈ Λ k, f a - ∫ x, f x * (v a x * g a x) ∂ν =
        (∫ x, α a x * g a x ∂ν) * f a - ∫ x, f x * (α a x * g a x) ∂ν + err a := fun a ha ↦ by
      have h2 : err a = f a * ∫ x, β a x * g a x ∂ν - ∫ x, f x * (β a x * g a x) ∂ν := by
        rw [← integral_const_mul, ← integral_sub ((hβg a ha).const_mul _) (hfi _ (hβg a ha))]
        simp only [herr, sub_mul]
      have h3 : ∫ x, α a x * g a x ∂ν + ∫ x, β a x * g a x ∂ν = 1 := by
        rw [← integral_add (hαg a ha) (hβg a ha), ← (hg a ha).2.2]
        congr 1 with x
        simp only [hβ, hv]
        ring
      have h4 : ∫ x, f x * (α a x * g a x) ∂ν + ∫ x, f x * (β a x * g a x) ∂ν =
          ∫ x, f x * (v a x * g a x) ∂ν := by
        rw [← integral_add (hfi _ (hαg a ha)) (hfi _ (hβg a ha))]
        congr 1 with x
        simp only [hβ]
        ring
      rw [h2]
      linear_combination -(f a) * h3 + h4
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun a ha ↦ hfi _ (hvg a ha),
      integral_finsetSum _ fun a ha ↦ hfi _ (hαg a ha), ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl h1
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
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add htr herrsum))
    (inv_nonneg.2 (hN k).le)).trans ?_
  rw [mul_add, mul_left_comm, mul_left_comm _ (2 * (B : ℝ))]
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 L.coe_nonneg)
    (mul_le_mul_of_nonneg_left h2 (by positivity))).trans ?_
  have h3 : (L : ℝ) * √(E3 * C) + 2 * B * √(E1 * C) ≤ C' * (L + B) := by
    have h4 := mul_le_mul_of_nonneg_left (le_max_left √(E3 * C) (2 * √(E1 * C))) L.coe_nonneg
    have h5 := mul_le_mul_of_nonneg_left (le_max_right √(E3 * C) (2 * √(E1 * C))) B.coe_nonneg
    rw [hC']
    linarith
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right h3 (Real.sqrt_nonneg _))
  ring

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
  obtain ⟨S, _, hS0, ⟨R, hR⟩, _⟩ := hμ.exists_isCompact_bounds
  refine limsupLE_of_lipschitz fun f ⟨L, hL⟩ ⟨B, hfB⟩ ↦ ?_
  set g : M → ℝ := fun x ↦ (f x : ℝ) with hg
  have hgL : LipschitzWith L g := by
    have h : Isometry ((↑) : ℝ≥0 → ℝ) := Isometry.of_dist_eq fun _ _ ↦ rfl
    have := h.lipschitzWith.comp hL
    rwa [one_mul] at this
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦ (f x).coe_nonneg
  have hgB : ∀ x, |g x| ≤ B := fun x ↦ by
    rw [abs_of_nonneg (hg0 x)]
    exact NNReal.coe_le_coe.2 (hfB x)
  have hgi : Integrable g μeq :=
    Integrable.of_bound hgL.continuous.aestronglyMeasurable (B : ℝ) (ae_of_all _ hgB)
  -- the cut-off
  set η : M → ℝ := fun x ↦ max 0 (min 1 (R + 1 - ‖(x : Rn m)‖)) with hη
  have hη0 : ∀ x, 0 ≤ η x := fun x ↦ le_max_left _ _
  have hη1 : ∀ x, η x ≤ 1 := fun x ↦ max_le zero_le_one (min_le_left _ _)
  have hηc : Continuous η := by fun_prop
  have hηS : ∀ x ∈ S, η x = 1 := fun x hx ↦ by
    have := hR x hx
    simp only [hη]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hηs : HasCompactSupport η := by
    have hc : IsCompact ((↑) ⁻¹' closedBall (0 : Rn m) (R + 1) : Set M) :=
      hM.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall _ _)
    refine HasCompactSupport.intro hc fun x hx ↦ ?_
    rw [mem_preimage, mem_closedBall_zero_iff, not_le] at hx
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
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
        ENNReal.ofReal ((dimPoly M k : ℝ)⁻¹ * ∑ a ∈ Λ k, g a) := by
      rw [ENNReal.ofReal_mul (inv_nonneg.2 (hN _).le), ENNReal.ofReal_inv_of_pos (hN _),
        ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hg0 a]
      simp only [countingMeasure, lintegral_smul_measure, lintegral_finsetSum_measure,
        lintegral_dirac, smul_eq_mul, hg, ENNReal.ofReal_coe_nnreal]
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
      simp only [hu, hηS x hx, mul_one]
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
