/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Estimates.Bernstein
public import RealSampling.Estimates.Peak
public import RealSampling.Hilbert.OffDiagonal

/-!
# The kernel of a compact submanifold with a volume form

The estimates (1.4) of Theorem 2 and their consequences. See `blueprint/M09_Estimates.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)} {μ : Measure M} {K : ℕ → M → M → ℝ}

/-- With the weight `φ = 0` the measure `e^{-kφ} μ` is `μ`. -/
theorem weightedMeasure_zero (μ : Measure M) (k : ℕ) :
    weightedMeasure μ (fun _ ↦ 0) k = μ := by
  have : (fun _ : M ↦ ENNReal.ofReal (Real.exp (-(k * 0)))) = 1 := by
    funext; simp
  rw [weightedMeasure, this, withDensity_one]

private lemma integrable_of_continuous [CompactSpace M] (ν : Measure M) [IsFiniteMeasure ν]
    {f : M → ℝ} (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma IsVolumeForm.absolutelyContinuous (hμ : IsVolumeForm n M μ) :
    μ ≪ vol n M ∧ vol n M ≪ μ := by
  obtain ⟨w, hw, hw0, rfl⟩ := hμ
  refine ⟨withDensity_absolutelyContinuous _ _, withDensity_absolutelyContinuous'
    (by fun_prop) (Eventually.of_forall fun x ↦ ?_)⟩
  simpa using hw0 x

private lemma IsVolumeForm.isFiniteMeasure' (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (hμ : IsVolumeForm n M μ) : IsFiniteMeasure μ := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  have := isFiniteMeasure_vol hM hs
  obtain ⟨w, hw, -, rfl⟩ := hμ
  exact isFiniteMeasure_withDensity_ofReal (integrable_of_continuous _ hw).hasFiniteIntegral

/-- The integrals of nonnegative continuous functions with respect to a volume form and to the
volume of `M` are comparable. -/
theorem IsVolumeForm.exists_integral_le (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (hμ : IsVolumeForm n M μ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ f : M → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
      ∫ x, f x ∂μ ≤ C * ∫ x, f x ∂vol n M ∧ ∫ x, f x ∂vol n M ≤ C * ∫ x, f x ∂μ := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  have := isFiniteMeasure_vol hM hs
  obtain ⟨w, hw, hw0, rfl⟩ := hμ
  obtain ⟨B, hB⟩ := (isCompact_range hw).bddAbove
  obtain ⟨B', hB'⟩ := (isCompact_range (hw.inv₀ fun x ↦ (hw0 x).ne')).bddAbove
  refine ⟨max 1 (max B B'), le_max_left _ _, fun f hf hf0 ↦ ?_⟩
  set C := max 1 (max B B')
  have hwC : ∀ x, w x ≤ C := fun x ↦
    (hB (mem_range_self x)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hwC' : ∀ x, 1 ≤ C * w x := fun x ↦ by
    have h : (w x)⁻¹ ≤ C :=
      (hB' (mem_range_self x)).trans ((le_max_right _ _).trans (le_max_right _ _))
    rwa [inv_le_iff_one_le_mul₀ (hw0 x)] at h
  have e : ∫ x, f x ∂(vol n M).withDensity (fun x ↦ ENNReal.ofReal (w x)) =
      ∫ x, w x * f x ∂vol n M := by
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun x ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hw0 _).le, smul_eq_mul]
  have hwf : Integrable (fun x ↦ w x * f x) (vol n M) := integrable_of_continuous _ (hw.mul hf)
  have hf' : Integrable f (vol n M) := integrable_of_continuous _ hf
  rw [e, ← integral_const_mul, ← integral_const_mul]
  refine ⟨integral_mono hwf (hf'.const_mul _) fun x ↦
    mul_le_mul_of_nonneg_right (hwC x) (hf0 x), integral_mono hf' (hwf.const_mul _) fun x ↦ ?_⟩
  have := mul_le_mul_of_nonneg_right (hwC' x) (hf0 x)
  rwa [one_mul, mul_assoc] at this

/-- A volume form on a compact submanifold, with the weight `0`, satisfies the standing assumptions
on the measure and the weight; in particular it does not charge only the zeros of a polynomial. -/
theorem IsVolumeForm.isWeightedMeasure (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (hμ : IsVolumeForm n M μ) : IsWeightedMeasure M μ fun _ ↦ 0 := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  refine ⟨hμ.isFiniteMeasure' hM hs, ⟨univ, isCompact_univ, by simp⟩, continuous_const,
    fun p hp ↦ ?_⟩
  exact (isL2Space_vol hM hs p.totalDegree).eq_zero _
    (Submodule.mem_map_of_mem ((MvPolynomial.mem_restrictTotalDegree _ _ _).2 le_rfl))
    (hμ.absolutelyContinuous.2.ae_le hp)

/-- A volume form on a compact submanifold has full support. -/
theorem IsVolumeForm.support_eq (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (hμ : IsVolumeForm n M μ) : μ.support = univ := by
  have := isOpenPosMeasure_vol hM hs
  have := hμ.absolutelyContinuous.2.isOpenPosMeasure
  exact Measure.support_eq_univ

private lemma IsVolumeForm.isL2Space (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (hμ : IsVolumeForm n M μ) (k : ℕ) : IsL2Space (polySpace M k) μ := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  have := hμ.isFiniteMeasure' hM hs
  refine ⟨(isL2Space_vol hM hs k).finiteDimensional, fun f hf ↦ ?_, fun f hf h ↦ ?_⟩
  · exact (continuous_of_mem_polySpace hf).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (isL2Space_vol hM hs k).eq_zero f hf (hμ.absolutelyContinuous.2.ae_le h)

private lemma isKernel_of_isPolyKernel (hK : IsPolyKernel M μ (fun _ ↦ 0) K) (k : ℕ) :
    IsKernel (polySpace M k) μ (K k) := by
  simpa only [weightedMeasure_zero] using hK k

/-- **Theorem 2**, the estimates (1.4): `kⁿ / C ≤ K_k(x, x) ≤ C kⁿ`. -/
theorem IsVolumeForm.exists_kernel_bounds (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) (hμ : IsVolumeForm n M μ)
    (hK : IsPolyKernel M μ (fun _ ↦ 0) K) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x,
      C⁻¹ * (k : ℝ) ^ n ≤ K k x x ∧ K k x x ≤ C * (k : ℝ) ^ n := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  obtain ⟨C₁, hC₁, hsq⟩ := exists_sq_le_mul_integral hM hs ha
  obtain ⟨C₂, hC₂, hint⟩ := hμ.exists_integral_le hM hs
  obtain ⟨C₃, c, hC₃, -, hpeak⟩ := exists_peak_polySpace hM hs
  have hC₂0 : 0 < C₂ := by linarith
  refine ⟨max (C₁ * C₂) (C₂ * C₃), lt_max_of_lt_left (mul_pos hC₁ hC₂0), fun k hk x ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkn : (0 : ℝ) < (k : ℝ) ^ n := pow_pos hk0 n
  have hKk := isKernel_of_isPolyKernel hK k
  constructor
  · obtain ⟨f, hf, hfx, -, hfi⟩ := hpeak k hk x
    have hcf := continuous_of_mem_polySpace hf
    have h1 := hKk.sq_le (hμ.isL2Space hM hs k) hf x
    rw [hfx, one_pow] at h1
    have h2 : ∫ y, f y ^ 2 ∂μ ≤ C₂ * C₃ * ((k : ℝ) ^ n)⁻¹ := by
      refine (hint _ (hcf.pow 2) fun y ↦ sq_nonneg _).1.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hfi hC₂0.le
    have h3 : 1 ≤ K k x x * (C₂ * C₃) / (k : ℝ) ^ n := by
      refine h1.trans ((mul_le_mul_of_nonneg_left h2 (hKk.diag_nonneg x)).trans_eq ?_)
      ring
    rw [le_div_iff₀ hkn, one_mul] at h3
    rw [inv_mul_le_iff₀ (lt_max_of_lt_right (mul_pos hC₂0 hC₃)), mul_comm]
    exact h3.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (hKk.diag_nonneg x))
  · have hf := hKk.mem x
    have hcf := continuous_of_mem_polySpace hf
    have h1 := hsq k hk _ hf x
    have h2 := (hint _ (hcf.pow 2) fun y ↦ sq_nonneg _).2
    simp only [Pi.pow_apply] at h2
    rw [← hKk.diag_eq] at h2
    have h3 : K k x x * K k x x ≤ C₁ * C₂ * (k : ℝ) ^ n * K k x x := by
      rw [← sq]
      refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
      ring
    rcases (hKk.diag_nonneg x).eq_or_lt with h0 | h0
    · rw [← h0]
      exact mul_nonneg (le_max_of_le_left (mul_pos hC₁ hC₂0).le) hkn.le
    exact (le_of_mul_le_mul_right h3 h0).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hkn.le)

/-- The kernel of degree `0` is at most the kernel of degree `1`. -/
private lemma IsVolumeForm.kernel_zero_le (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (hμ : IsVolumeForm n M μ) (hK : IsPolyKernel M μ (fun _ ↦ 0) K) (x : M) :
    K 0 x x ≤ K 1 x x := by
  have h01 : polySpace M 0 ≤ polySpace M 1 := by
    refine Submodule.map_mono fun p hp ↦ ?_
    rw [MvPolynomial.mem_restrictTotalDegree] at hp ⊢
    omega
  have h := (isKernel_of_isPolyKernel hK 0).diag_le_mul (hμ.isL2Space hM hs 1)
    (isKernel_of_isPolyKernel hK 1) h01 (C := 1) zero_le_one (fun f _ ↦ (one_mul _).ge) x
  rwa [one_mul] at h

/-- **Theorem 2**: a volume form has the Bernstein-Markov property: `K_k(x, x)` grows
subexponentially in `k`. -/
theorem IsVolumeForm.bernsteinMarkov (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) (hμ : IsVolumeForm n M μ)
    (hK : IsPolyKernel M μ (fun _ ↦ 0) K) : BernsteinMarkov μ (fun _ ↦ 0) K := by
  intro ε hε
  obtain ⟨C, hC, hb⟩ := hμ.exists_kernel_bounds hM hs ha hK
  set D : ℝ := n.factorial / ε ^ n
  have : 0 ≤ D := by positivity
  refine ⟨C * max 1 D, fun k x _ ↦ ?_⟩
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one, mul_assoc]
  have hexp : 1 ≤ Real.exp (ε * k) := Real.one_le_exp (by positivity)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h := (hμ.kernel_zero_le hM hs hK x).trans (hb 1 le_rfl x).2
    rw [Nat.cast_one, one_pow] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) hexp
  refine (hb k hk x).2.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  have h := Real.pow_div_factorial_le_exp (ε * k) (by positivity) n
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  have h' : (k : ℝ) ^ n ≤ D * Real.exp (ε * k) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  exact h'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))

/-- **Theorem 2**: a volume form has moderate growth: `K_{k+1}(x, x)` is bounded by a constant
times `K_k(x, x)`. -/
theorem IsVolumeForm.moderateGrowth (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) (hμ : IsVolumeForm n M μ)
    (hK : IsPolyKernel M μ (fun _ ↦ 0) K) : ModerateGrowth μ K := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  have := hμ.isFiniteMeasure' hM hs
  obtain ⟨C, hC, hb⟩ := hμ.exists_kernel_bounds hM hs ha hK
  set V := μ.real univ
  have : 0 ≤ V := measureReal_nonneg
  refine ⟨max (C * C * 2 ^ n) (C * V), fun k x _ ↦ ?_⟩
  have hK0 := (isKernel_of_isPolyKernel hK k).diag_nonneg x
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 := (hb 1 le_rfl x).2
    rw [Nat.cast_one, one_pow, mul_one] at h1
    have hone : (1 : M → ℝ) ∈ polySpace M 0 := by
      have e : polyFun M 1 = 1 := by ext y; simp [polyFun]
      rw [← e]
      exact Submodule.mem_map_of_mem ((MvPolynomial.mem_restrictTotalDegree _ _ _).2 (by simp))
    have h2 := (isKernel_of_isPolyKernel hK 0).sq_le (hμ.isL2Space hM hs 0) hone x
    simp only [Pi.one_apply, one_pow, integral_const, smul_eq_mul, mul_one] at h2
    calc K (0 + 1) x x ≤ C * 1 := by rw [mul_one]; exact h1
      _ ≤ C * (K 0 x x * V) := mul_le_mul_of_nonneg_left h2 hC.le
      _ = C * V * K 0 x x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hK0
  have h1 := (hb (k + 1) (by omega) x).2
  have h2 := (hb k hk x).1
  rw [inv_mul_le_iff₀ hC] at h2
  have h3 : ((k + 1 : ℕ) : ℝ) ^ n ≤ 2 ^ n * (k : ℝ) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : k + 1 ≤ 2 * k)) n
  calc K (k + 1) x x ≤ C * (2 ^ n * (k : ℝ) ^ n) :=
        h1.trans (mul_le_mul_of_nonneg_left h3 hC.le)
    _ ≤ C * (2 ^ n * (C * K k x x)) := by gcongr
    _ = C * C * 2 ^ n * K k x x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hK0

private lemma isVolumeForm_vol : IsVolumeForm n M (vol n M) :=
  ⟨1, continuous_const, fun _ ↦ one_pos, by
    rw [show (fun x : M ↦ ENNReal.ofReal ((1 : M → ℝ) x)) = 1 by funext x; simp,
      withDensity_one]⟩

/-- `N_k` is comparable to `kⁿ`. -/
theorem exists_dimPoly_bounds (hM : IsCompact M) (hne : M.Nonempty) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      C⁻¹ * (k : ℝ) ^ n ≤ dimPoly M k ∧ (dimPoly M k : ℝ) ≤ C * (k : ℝ) ^ n := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  have := isFiniteMeasure_vol hM hs
  have hμ : IsVolumeForm n M (vol n M) := isVolumeForm_vol
  choose K hK using fun k ↦ exists_isKernel (isL2Space_vol hM hs k)
  have hpK : IsPolyKernel M (vol n M) (fun _ ↦ 0) K := fun k ↦ by
    rw [weightedMeasure_zero]; exact hK k
  obtain ⟨C, hC, hb⟩ := hμ.exists_kernel_bounds hM hs ha hpK
  set V := (vol n M).real univ
  have hV : 0 < V := by
    have := isOpenPosMeasure_vol hM hs
    have : Nonempty M := hne.to_subtype
    exact ENNReal.toReal_pos (isOpen_univ.measure_pos (vol n M) univ_nonempty).ne'
      (measure_ne_top _ _)
  refine ⟨max (C * V) (C / V), lt_max_of_lt_left (mul_pos hC hV), fun k hk ↦ ?_⟩
  have hkn : (0 : ℝ) ≤ (k : ℝ) ^ n := by positivity
  have hN : (dimPoly M k : ℝ) = ∫ x, K k x x ∂vol n M :=
    ((hK k).integral_diag (isL2Space_vol hM hs k)).symm
  have hint := (hK k).integrable_diag (isL2Space_vol hM hs k)
  have hlow : V * (C⁻¹ * (k : ℝ) ^ n) ≤ dimPoly M k := by
    have h := integral_mono (integrable_const _) hint fun x ↦ (hb k hk x).1
    rwa [integral_const, smul_eq_mul, ← hN] at h
  have hup : (dimPoly M k : ℝ) ≤ V * (C * (k : ℝ) ^ n) := by
    have h := integral_mono hint (integrable_const _) fun x ↦ (hb k hk x).2
    rwa [integral_const, smul_eq_mul, ← hN] at h
  constructor
  · refine le_trans ?_ hlow
    rw [← mul_assoc, ← div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ hkn
    rw [inv_le_comm₀ (lt_max_of_lt_left (mul_pos hC hV)) (div_pos hV hC), inv_div]
    exact le_max_right _ _
  · refine hup.trans ?_
    rw [← mul_assoc, mul_comm V]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hkn

/-- Two finite measures that are ordered on the nonnegative continuous functions are ordered. -/
private lemma le_of_forall_integral_le {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ₁ μ₂ : Measure X) [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂]
    (h : ∀ f : X → ℝ, Continuous f → (∀ x, 0 ≤ f x) → ∫ x, f x ∂μ₁ ≤ ∫ x, f x ∂μ₂) :
    μ₁ ≤ μ₂ := by
  have hclosed : ∀ F : Set X, IsClosed F → μ₁ F ≤ μ₂ F := by
    intro F hF
    have hδ : ∀ i : ℕ, (0 : ℝ) < 1 / (i + 1) := fun i ↦ by positivity
    have hlim : ∀ ν : Measure X, IsFiniteMeasure ν →
        Tendsto (fun i ↦ ∫⁻ x, (thickenedIndicator (hδ i) F x : ℝ≥0∞) ∂ν) atTop (𝓝 (ν F)) :=
      fun ν _ ↦ tendsto_lintegral_thickenedIndicator_of_isClosed ν hF hδ
        tendsto_one_div_add_atTop_nhds_zero_nat
    refine le_of_tendsto_of_tendsto' (hlim μ₁ inferInstance) (hlim μ₂ inferInstance) fun i ↦ ?_
    set g : X → ℝ := fun x ↦ (thickenedIndicator (hδ i) F x : ℝ) with hg
    have hc : Continuous g :=
      NNReal.continuous_coe.comp (thickenedIndicator (hδ i) F).continuous
    have e : ∀ ν : Measure X, IsFiniteMeasure ν →
        ∫⁻ x, (thickenedIndicator (hδ i) F x : ℝ≥0∞) ∂ν = ENNReal.ofReal (∫ x, g x ∂ν) := by
      intro ν _
      rw [ofReal_integral_eq_lintegral_ofReal
        (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (Eventually.of_forall fun x ↦ NNReal.coe_nonneg _)]
      simp only [hg, ENNReal.ofReal_coe_nnreal]
    rw [e μ₁ inferInstance, e μ₂ inferInstance]
    exact ENNReal.ofReal_le_ofReal (h g hc fun x ↦ NNReal.coe_nonneg _)
  refine Measure.le_iff.2 fun s hs ↦ ?_
  refine le_of_forall_lt fun r hr ↦ ?_
  obtain ⟨F, hFs, hF, hrF⟩ := hs.exists_isClosed_lt_add (μ := μ₁) (measure_ne_top _ _)
    (tsub_pos_of_lt hr).ne'
  have : r < μ₁ F := by
    by_contra hcon
    rw [not_lt] at hcon
    have := hrF.trans_le (add_le_add_left hcon (μ₁ s - r))
    rw [add_tsub_cancel_of_le hr.le] at this
    exact lt_irrefl _ this
  exact this.trans_le ((hclosed F hF).trans (measure_mono hFs))

/-- The estimates (2.4): a weak limit of the Bergman measures is comparable to the volume of `M`.
-/
theorem IsVolumeForm.exists_limit_bounds (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) (hμ : IsVolumeForm n M μ)
    (hK : IsPolyKernel M μ (fun _ ↦ 0) K) {μeq : Measure M} [IsProbabilityMeasure μeq]
    (hlim : BergmanConvergence M μ (fun _ ↦ 0) K μeq) :
    ∃ D : ℝ≥0, 0 < D ∧ μeq ≤ D • vol n M ∧ vol n M ≤ D • μeq := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  have := isFiniteMeasure_vol hM hs
  have := hμ.isFiniteMeasure' hM hs
  have hne : M.Nonempty := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μeq
    exact ⟨x, x.property⟩
  obtain ⟨C, hC, hb⟩ := hμ.exists_kernel_bounds hM hs ha hK
  obtain ⟨C₁, hC₁, hN⟩ := exists_dimPoly_bounds hM hne hs ha
  obtain ⟨C₂, hC₂, hint⟩ := hμ.exists_integral_le hM hs
  have hC₂0 : 0 < C₂ := by linarith
  set D : ℝ := C₁ * C * C₂ with hD
  have hD0 : 0 < D := by positivity
  have key : ∀ f : M → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
      ∫ x, f x ∂μeq ≤ D * ∫ x, f x ∂vol n M ∧ ∫ x, f x ∂vol n M ≤ D * ∫ x, f x ∂μeq := by
    intro f hf hf0
    have h := hlim f hf (HasCompactSupport.of_compactSpace _)
    simp only [weightedMeasure_zero] at h
    have hf0' : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf0
    have hev : ∀ᶠ k : ℕ in atTop,
        (C₁ * C)⁻¹ * ∫ x, f x ∂μ ≤ (dimPoly M k : ℝ)⁻¹ * ∫ x, f x * K k x x ∂μ ∧
          (dimPoly M k : ℝ)⁻¹ * ∫ x, f x * K k x x ∂μ ≤ C₁ * C * ∫ x, f x ∂μ := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have : (0 : ℝ) < (k : ℝ) ^ n := pow_pos (by exact_mod_cast hk) n
      have hN0 : (0 : ℝ) < dimPoly M k := lt_of_lt_of_le (by positivity) (hN k hk).1
      have hKk := isKernel_of_isPolyKernel hK k
      have hfi : Integrable f μ := integrable_of_continuous _ hf
      have hfK : Integrable (fun x ↦ f x * K k x x) μ := by
        set F := BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩
        exact (hKk.integrable_diag (hμ.isL2Space hM hs k)).bdd_mul (c := ‖F‖)
          hf.aestronglyMeasurable (Eventually.of_forall F.norm_coe_le_norm)
      have hlow : C⁻¹ * (k : ℝ) ^ n * ∫ x, f x ∂μ ≤ ∫ x, f x * K k x x ∂μ := by
        rw [← integral_const_mul]
        refine integral_mono (hfi.const_mul _) hfK fun x ↦ ?_
        dsimp only
        rw [mul_comm (f x)]
        exact mul_le_mul_of_nonneg_right (hb k hk x).1 (hf0 x)
      have hup : ∫ x, f x * K k x x ∂μ ≤ C * (k : ℝ) ^ n * ∫ x, f x ∂μ := by
        rw [← integral_const_mul]
        refine integral_mono hfK (hfi.const_mul _) fun x ↦ ?_
        dsimp only
        rw [mul_comm (f x)]
        exact mul_le_mul_of_nonneg_right (hb k hk x).2 (hf0 x)
      have hI : 0 ≤ ∫ x, f x * K k x x ∂μ :=
        integral_nonneg fun x ↦ mul_nonneg (hf0 x) (hKk.diag_nonneg x)
      constructor
      · have h1 : (C₁ * (k : ℝ) ^ n)⁻¹ ≤ (dimPoly M k : ℝ)⁻¹ := inv_anti₀ hN0 (hN k hk).2
        refine le_trans (le_of_eq ?_) (mul_le_mul h1 hlow (by positivity) (by positivity))
        field_simp
      · have h1 : (dimPoly M k : ℝ)⁻¹ ≤ C₁ * ((k : ℝ) ^ n)⁻¹ := by
          have := inv_anti₀ (by positivity) (hN k hk).1
          rwa [mul_inv, inv_inv] at this
        refine (mul_le_mul h1 hup hI (by positivity)).trans_eq ?_
        field_simp
    have hup : ∫ x, f x ∂μeq ≤ C₁ * C * ∫ x, f x ∂μ :=
      le_of_tendsto h (hev.mono fun _ h ↦ h.2)
    have hlow : (C₁ * C)⁻¹ * ∫ x, f x ∂μ ≤ ∫ x, f x ∂μeq :=
      ge_of_tendsto h (hev.mono fun _ h ↦ h.1)
    rw [inv_mul_le_iff₀ (by positivity)] at hlow
    constructor
    · refine hup.trans ?_
      rw [hD, mul_assoc (C₁ * C)]
      exact mul_le_mul_of_nonneg_left (hint f hf hf0).1 (by positivity)
    · refine (hint f hf hf0).2.trans ((mul_le_mul_of_nonneg_left hlow hC₂0.le).trans_eq ?_)
      rw [hD]; ring
  refine ⟨D.toNNReal, Real.toNNReal_pos.2 hD0, ?_, ?_⟩
  · refine le_of_forall_integral_le μeq (D.toNNReal • vol n M) fun f hf hf0 ↦ ?_
    rw [integral_smul_nnreal_measure, NNReal.smul_def, Real.coe_toNNReal _ hD0.le]
    exact (key f hf hf0).1
  · refine le_of_forall_integral_le (vol n M) (D.toNNReal • μeq) fun f hf hf0 ↦ ?_
    rw [integral_smul_nnreal_measure, NNReal.smul_def, Real.coe_toNNReal _ hD0.le]
    exact (key f hf hf0).2

end RealSampling
