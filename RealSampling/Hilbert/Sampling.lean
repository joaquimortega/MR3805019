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
# Necessary condition for sampling

Theorem 1 of Berman and Ortega-Cerdà, *Sampling of real multivariate polynomials and
pluripotential theory*, for every weak limit of the Bergman measures: the density of a sampling
sequence is at least the limit. The moderate growth (2.2) is not needed. The proof builds, from the
dual frame of the normalized kernels, a transport plan between the measures of the points and the
Bergman measures whose cost tends to zero by Theorem 17. See `blueprint/M04_Sampling.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m : ℕ} {M : Set (Rn m)} {μ : Measure M} {φ : M → ℝ} {K : ℕ → M → M → ℝ}
  {Λ : ℕ → Finset M}

/-- The Bessel inequality bounds the number of points: `#Λ_k ≤ C N_k`. -/
theorem IsSampling.exists_card_le (hμ : IsWeightedMeasure M μ φ) (hK : IsPolyKernel M μ φ K)
    (hΛ : IsSampling M μ φ K Λ) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ((Λ k).card : ℝ) ≤ C * dimPoly M k := by
  obtain ⟨C, _, hC⟩ := hΛ
  refine ⟨C, fun k hk ↦ ?_⟩
  obtain ⟨e, he⟩ := (hμ.isL2Space k k).exists_isONB
  have h1 : ∀ a : M, ∑ i, e i a ^ 2 / K k a a = 1 := fun a ↦ by
    rw [← Finset.sum_div]
    simp only [sq]
    rw [← (hK k).eq_sum he, div_self (hK.diag_pos hμ k a).ne']
  have h2 : ∀ i, ∑ a ∈ Λ k, e i a ^ 2 / K k a a ≤ C := fun i ↦ by
    have h := (hC k hk (e i) (he.mem i)).2
    simp only [sq (e i _)] at h ⊢
    rwa [he.integral_mul, ite_eq_left rfl, mul_one] at h
  calc ((Λ k).card : ℝ) = ∑ a ∈ Λ k, ∑ i, e i a ^ 2 / K k a a := by simp [h1]
    _ = ∑ i, ∑ a ∈ Λ k, e i a ^ 2 / K k a a := Finset.sum_comm
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (polySpace M k)), C := Finset.sum_le_sum fun i _ ↦ h2 i
    _ = C * dimPoly M k := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm, dimPoly]

/-- The integrals with respect to two consecutive weighted measures are comparable. -/
private theorem integral_weightedMeasure_succ (hμ : IsWeightedMeasure M μ φ) {S : Set M}
    (hS : IsCompact S) (hS0 : μ Sᶜ = 0) {c : ℝ} (hc : ∀ x ∈ S, |φ x| ≤ c) (k : ℕ) {f : M → ℝ}
    (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) :
    Real.exp (-c) * ∫ x, f x ∂weightedMeasure μ φ k ≤ ∫ x, f x ∂weightedMeasure μ φ (k + 1) ∧
      ∫ x, f x ∂weightedMeasure μ φ (k + 1) ≤ Real.exp c * ∫ x, f x ∂weightedMeasure μ φ k := by
  have := hμ.isFiniteMeasure
  have hφ := hμ.continuous
  have heq : ∀ j : ℕ, ∫ x, f x ∂weightedMeasure μ φ j = ∫ x, Real.exp (-(j * φ x)) * f x ∂μ := by
    intro j
    rw [weightedMeasure, integral_withDensity_eq_integral_toReal_smul]
    · simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    · exact ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))
    · exact ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hint : ∀ j : ℕ, Integrable (fun x ↦ Real.exp (-(j * φ x)) * f x) μ := fun j ↦
    integrable_of_continuous_of_compl hS hS0 (by fun_prop)
  have hexp : ∀ x, Real.exp (-(((k + 1 : ℕ) : ℝ) * φ x)) =
      Real.exp (-(φ x)) * Real.exp (-(k * φ x)) := fun x ↦ by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [heq, heq, ← integral_const_mul, ← integral_const_mul]
  constructor
  · refine integral_mono_ae ((hint k).const_mul _) (hint (k + 1)) ?_
    filter_upwards [mem_ae_iff.2 hS0] with x hx
    rw [hexp, mul_assoc]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg (abs_le.1 (hc x hx)).2))
      (mul_nonneg (Real.exp_pos _).le (hf0 x))
  · refine integral_mono_ae (hint (k + 1)) ((hint k).const_mul _) ?_
    filter_upwards [mem_ae_iff.2 hS0] with x hx
    rw [hexp, mul_assoc]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le.1 (abs_le.1 (hc x hx)).1))
      (mul_nonneg (Real.exp_pos _).le (hf0 x))

/-- The sampling inequalities in degree `k + 1`, with the norm of `L²(e^{-kφ} μ)` instead of that
of `L²(e^{-(k+1)φ} μ)`. -/
private theorem sampling_succ (hμ : IsWeightedMeasure M μ φ) {S : Set M} (hS : IsCompact S)
    (hS0 : μ Sᶜ = 0) {c : ℝ} (hc : ∀ x ∈ S, |φ x| ≤ c) {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ k : ℕ, 1 ≤ k → ∀ f ∈ polySpace M k,
      C⁻¹ * ∫ x, f x ^ 2 ∂weightedMeasure μ φ k ≤ ∑ a ∈ Λ k, f a ^ 2 / K k a a ∧
        ∑ a ∈ Λ k, f a ^ 2 / K k a a ≤ C * ∫ x, f x ^ 2 ∂weightedMeasure μ φ k)
    (k : ℕ) {f : M → ℝ} (hf : f ∈ polySpace M (k + 1)) :
    C⁻¹ * Real.exp (-c) * ∫ x, f x ^ 2 ∂weightedMeasure μ φ k ≤
        ∑ a ∈ Λ (k + 1), f a ^ 2 / K (k + 1) a a ∧
      ∑ a ∈ Λ (k + 1), f a ^ 2 / K (k + 1) a a ≤
        C * Real.exp c * ∫ x, f x ^ 2 ∂weightedMeasure μ φ k := by
  have h := hC (k + 1) (by lia) f hf
  have hw := integral_weightedMeasure_succ hμ hS hS0 hc k
    ((continuous_of_mem_polySpace hf).pow 2) fun x ↦ sq_nonneg _
  constructor
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hw.1 (inv_nonneg.2 hC0.le)).trans h.1
  · rw [mul_assoc]
    exact h.2.trans (mul_le_mul_of_nonneg_left hw.2 hC0.le)

/-- The estimate of the distance between `σ_k` and `β_k` in the proof of Theorem 1, in dual form:
there are weights `0 ≤ c_λ ≤ 1` with `|N_k⁻¹ ∑ c_λ f(λ) - N_k⁻¹ ∫ f B_k dμ| ≤ C Lip(f) / √k`. The
points are those of `Λ_{k+1}`. -/
theorem IsSampling.exists_weights (hμ : IsWeightedMeasure M μ φ) (hK : IsPolyKernel M μ φ K)
    (hΛ : IsSampling M μ φ K Λ) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∃ c : M → ℝ, (∀ a ∈ Λ (k + 1), 0 ≤ c a ∧ c a ≤ 1) ∧
      ∀ (f : M → ℝ) (L : ℝ≥0), LipschitzWith L f →
        |(dimPoly M k : ℝ)⁻¹ * ∑ a ∈ Λ (k + 1), c a * f a -
            (dimPoly M k : ℝ)⁻¹ * ∫ x, f x * K k x x ∂weightedMeasure μ φ k| ≤ C * L / √k := by
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨0, fun k _ ↦ ⟨0, by simp, fun f L _ ↦ ?_⟩⟩
    simp [Finset.eq_empty_of_isEmpty (Λ (k + 1)), integral_of_isEmpty]
  have hne : M.Nonempty := nonempty_coe_sort.1 hM
  obtain ⟨S, hS, hS0, ⟨R, hR⟩, c0, hc0⟩ := hμ.exists_isCompact_bounds
  obtain ⟨C3, hC3⟩ := hΛ.exists_card_le hμ hK
  obtain ⟨C, hCpos, hC⟩ := hΛ
  obtain ⟨C2, hC2pos, hC2⟩ := exists_dimPoly_succ_sub_le M
  obtain ⟨C4, hC4⟩ := (tendsto_dimPoly_succ_div hne).bddAbove_range
  have hN : ∀ k, (0 : ℝ) < dimPoly M k := fun k ↦ by exact_mod_cast dimPoly_pos hne k
  have hC4' : ∀ k, (dimPoly M (k + 1) : ℝ) ≤ C4 * dimPoly M k := fun k ↦
    (div_le_iff₀ (hN k)).1 (hC4 (mem_range_self k))
  have hC40 : 0 ≤ C4 :=
    (div_nonneg (hN 1).le (hN 0).le).trans (hC4 (mem_range_self 0))
  set A : ℝ := C⁻¹ * Real.exp (-c0)
  have hA : 0 < A := mul_pos (inv_pos.2 hCpos) (Real.exp_pos _)
  set E : ℝ := C * Real.exp c0 * (2 * m * R ^ 2 * C2) with hE
  set F : ℝ := max C3 0 * C4 * A⁻¹ with hF
  have hE0 : 0 ≤ E := by positivity
  have hF0 : 0 ≤ F := mul_nonneg (mul_nonneg (le_max_right _ _) hC40) (inv_nonneg.2 hA.le)
  refine ⟨√(E * F), fun k hk ↦ ?_⟩
  have := hμ.isFiniteMeasure_weightedMeasure k
  set ν := weightedMeasure μ φ k
  have hν0 : ν Sᶜ = 0 := weightedMeasure_compl_eq_zero hS0 k
  have hVk := hμ.isL2Space k k
  set v : M → M → ℝ := fun a x ↦ K k a x / √(K (k + 1) a a) with hv
  have hvmem : ∀ a, v a ∈ polySpace M k := fun a ↦ (hK k).div_const_mem a _
  have hsq : ∀ a, √(K (k + 1) a a) ^ 2 = K (k + 1) a a := fun a ↦
    Real.sq_sqrt (hK.diag_pos hμ _ a).le
  have hframe : ∀ f ∈ polySpace M k, A * ∫ x, f x ^ 2 ∂ν ≤
      ∑ a ∈ Λ (k + 1), (∫ x, f x * v a x ∂ν) ^ 2 := by
    intro f hf
    have h1 : ∀ a, ∫ x, f x * v a x ∂ν = f a / √(K (k + 1) a a) := fun a ↦ by
      rw [← (hK k).reproducing f hf a, ← integral_div]
      congr 1 with x
      simp only [hv]
      ring
    simp only [h1, div_pow, hsq]
    exact (sampling_succ hμ hS hS0 hc0 hCpos hC k (polySpace_mono k.le_succ hf)).1
  obtain ⟨g, hg, hrec⟩ := hVk.exists_dual_frame (Λ (k + 1)) (fun a _ ↦ hvmem a) hA hframe
  refine ⟨fun a ↦ ∫ x, v a x * g a x ∂ν, fun a ha ↦ ⟨(hg a ha).2.2.1, (hg a ha).2.2.2⟩,
    fun f L hf ↦ ?_⟩
  have hdiag : ∀ x, ∑ a ∈ Λ (k + 1), v a x * g a x = K k x x := fun x ↦ by
    rw [hrec (K k x) ((hK k).mem x) x]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [(hK k).reproducing (v a) (hvmem a) x]
  have hmem : ∀ h : M → ℝ, Continuous h → MemLp h 2 ν := fun h hh ↦
    memLp_of_continuous_of_compl hS hν0 hh 2
  have hvc : ∀ a, Continuous (v a) := fun a ↦ continuous_of_mem_polySpace (hvmem a)
  -- the first marginal
  have hP : ∑ a ∈ Λ (k + 1), ∫ x, dist a x ^ 2 * v a x ^ 2 ∂ν ≤
      E * (dimPoly M k / k) := by
    have hRae : ∀ᵐ x : M ∂ν, ‖(x : Rn m)‖ ≤ R := by
      filter_upwards [mem_ae_iff.2 hν0] with x hx
      exact hR x hx
    have h1 := sum_integral_dist_sq_mul_div_sqrt_le hS hν0 hRae hVk (hK k) (Λ (k + 1))
      (w := fun a ↦ K (k + 1) a a) (fun a ↦ (hK.diag_pos hμ _ a).le) (D := C * Real.exp c0)
      fun f hf ↦ (sampling_succ hμ hS hS0 hc0 hCpos hC k hf).2
    have h2 := integral_dist_sq_mul_sq_le_div hk hVk hRae (hK k) hC2
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
    rw [hE]
    ring
  -- the second marginal
  have hQ : ∑ a ∈ Λ (k + 1), ∫ x, g a x ^ 2 ∂ν ≤ F * dimPoly M k := by
    refine (Finset.sum_le_sum fun a ha ↦ (hg a ha).2.1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h1 : ((Λ (k + 1)).card : ℝ) ≤ max C3 0 * (C4 * dimPoly M k) :=
      (hC3 (k + 1) (by lia)).trans <|
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hN _).le).trans <|
          mul_le_mul_of_nonneg_left (hC4' k) (le_max_right _ _)
    refine (mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hA.le)).trans_eq ?_
    rw [hF]
    ring
  have htr := abs_sum_sub_integral_le (ν := ν) (Λ (k + 1)) (v := v) (g := g) hf
    (fun a _ ↦ hmem _ (hvc a))
    (fun a ha ↦ hmem _ (continuous_of_mem_polySpace (hg a ha).1))
    (fun a _ ↦ hmem _ ((continuous_const.dist continuous_id).mul (hvc a))) le_rfl le_rfl
  simp only [hdiag] at htr
  rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.2 (hN k).le)]
  refine (mul_le_mul_of_nonneg_left htr (inv_nonneg.2 (hN k).le)).trans ?_
  rw [mul_left_comm, mul_comm √(E * F), mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ L.coe_nonneg
  exact inv_mul_sqrt_mul_le (hN k) (by positivity) hE0 hF0
    (Finset.sum_nonneg fun a _ ↦ integral_nonneg fun x ↦ sq_nonneg _) hP hQ

/-- **Theorem 1**, for a weak limit `μeq` of the Bergman measures `N_k⁻¹ B_k μ`, without the
theorem that identifies it with the equilibrium measure. -/
theorem IsSampling.liminfGE (hM : IsClosed M) (hμ : IsWeightedMeasure M μ φ)
    (hK : IsPolyKernel M μ φ K) (hΛ : IsSampling M μ φ K Λ) {μeq : Measure M}
    [IsProbabilityMeasure μeq] (hlim : BergmanConvergence M μ φ K μeq) :
    LiminfGE (fun k ↦ countingMeasure (dimPoly M k) (Λ k)) μeq := by
  have hne : M.Nonempty := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μeq
    exact ⟨x, x.property⟩
  have : ProperSpace M := ProperSpace.of_isClosed hM
  have hN : ∀ k, (0 : ℝ) < dimPoly M k := fun k ↦ by exact_mod_cast dimPoly_pos hne k
  obtain ⟨C, hC⟩ := hΛ.exists_weights hμ hK
  refine liminfGE_of_lipschitz fun f ⟨L, hL⟩ hfs ↦ ?_
  set g : M → ℝ := fun x ↦ (f x : ℝ) with hg
  have hgL : LipschitzWith L g :=
    LipschitzWith.of_dist_le_mul hL.dist_le_mul
  have hgs : HasCompactSupport g := hfs.comp_left NNReal.coe_zero
  have hgi : Integrable g μeq := hgL.continuous.integrable_of_hasCompactSupport hgs
  set t : ℕ → ℝ := fun k ↦
    (dimPoly M k : ℝ)⁻¹ * ∫ x, g x * K k x x ∂weightedMeasure μ φ k with ht
  set r : ℕ → ℝ := fun k ↦
    (dimPoly M k : ℝ) / dimPoly M (k + 1) * (t k - C * L / √k)
  set F : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ x, f x ∂countingMeasure (dimPoly M k) (Λ k)
  have hrlim : Tendsto r atTop (𝓝 (∫ x, g x ∂μeq)) := by
    have h1 : Tendsto (fun k ↦ (dimPoly M k : ℝ) / dimPoly M (k + 1)) atTop (𝓝 1) := by
      have := (tendsto_dimPoly_succ_div hne).inv₀ one_ne_zero
      simpa only [inv_div, inv_one] using this
    have h2 : Tendsto (fun k : ℕ ↦ C * L / √k) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
    have := h1.mul ((hlim g hgL.continuous hgs).sub h2)
    rw [sub_zero, one_mul] at this
    exact this
  have hle : ∀ k, 1 ≤ k → ENNReal.ofReal (r k) ≤ F (k + 1) := by
    intro k hk
    have hF' : F (k + 1) =
        ENNReal.ofReal ((dimPoly M (k + 1) : ℝ)⁻¹ * ∑ a ∈ Λ (k + 1), g a) :=
      lintegral_countingMeasure_ofReal (dimPoly_pos hne _) _ f
    rw [hF']
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨c, hc, h⟩ := hC k hk
    have h1 := (abs_le.1 (h g _ hgL)).1
    have h2 : ∑ a ∈ Λ (k + 1), c a * g a ≤ ∑ a ∈ Λ (k + 1), g a :=
      Finset.sum_le_sum fun a ha ↦ mul_le_of_le_one_left (f a).coe_nonneg (hc a ha).2
    have h3 : t k - C * L / √k ≤ (dimPoly M k : ℝ)⁻¹ * ∑ a ∈ Λ (k + 1), g a := by
      have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (hN k).le)
      simp only [ht]
      linarith
    refine (mul_le_mul_of_nonneg_left h3 (div_nonneg (hN _).le (hN _).le)).trans_eq ?_
    have := (hN k).ne'
    field_simp
  calc ∫⁻ x, f x ∂μeq = ENNReal.ofReal (∫ x, g x ∂μeq) := by
        rw [ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun x ↦ (f x).coe_nonneg)]
        simp only [hg, ENNReal.ofReal_coe_nnreal]
    _ = liminf (fun k ↦ ENNReal.ofReal (r k)) atTop :=
        (ENNReal.tendsto_ofReal hrlim).liminf_eq.symm
    _ ≤ liminf (fun k ↦ F (k + 1)) atTop :=
        liminf_le_liminf ((eventually_ge_atTop 1).mono hle)
    _ = liminf F atTop := liminf_nat_add F 1

end RealSampling
