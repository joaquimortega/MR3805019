/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Convex.KernelBounds
public import RealSampling.Equilibrium
public import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Smoothly bounded convex domains

A weak limit of the Bergman measures of a smoothly bounded convex domain is comparable to
`d(x)^{-1/2} dx`, `IsSmoothConvexDomain.exists_limit_bounds`, as Berman and Ortega-Cerdà say before
Theorem 4. It follows from the estimates (1.5) of `RealSampling.Convex.KernelBounds`, the growth
`kⁿ` of the dimension and a comparison of the two measures on continuous functions with compact
support. See `blueprint/M12_Convex.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {n : ℕ} {Ω : Set (Rn n)}
  {K : ℕ → ↥(univ : Set (Rn n)) → ↥(univ : Set (Rn n)) → ℝ}

/-! ## The dimension of the polynomials on `ℝⁿ` -/

/-- The dimension of the space of the polynomials of degree at most `k` on `ℝⁿ`. -/
theorem dimPoly_univ (k : ℕ) : dimPoly (univ : Set (Rn n)) k = (k + n).choose n := by
  have hinj : Function.Injective (polyFun (univ : Set (Rn n))) := by
    intro p q h
    refine MvPolynomial.funext fun y ↦ ?_
    simpa [polyFun_apply] using congrFun h ⟨WithLp.toLp 2 y, mem_univ _⟩
  refine (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm.trans ?_
  rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin]

/-- The dimension of the polynomials of degree at most `k` on `ℝⁿ` is comparable to `kⁿ`. -/
private lemma dimPoly_univ_bounds {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ n ≤ n.factorial * dimPoly (univ : Set (Rn n)) k ∧
      (dimPoly (univ : Set (Rn n)) k : ℝ) ≤ 2 ^ n * (k : ℝ) ^ n := by
  rw [dimPoly_univ]
  constructor
  · have h := Nat.pow_le_choose (α := ℝ) n (k + n)
    rw [show k + n + 1 - n = k + 1 by omega, div_le_iff₀' (by positivity)] at h
    refine le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ n) h
    exact_mod_cast Nat.le_succ k
  · have h : ((k + n).choose n : ℝ) ≤ ((k : ℝ) + 1) ^ n := by
      exact_mod_cast Nat.choose_add_le_add_one_pow k n
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [← mul_pow]
    exact h.trans (pow_le_pow_left₀ (by positivity) (by linarith) n)

/-! ## Comparison of measures -/

/-- Finite measures that compare on the nonnegative continuous functions with compact support
compare on all sets. -/
private lemma measure_le_of_lintegral_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (D : ℝ≥0)
    (h : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ D * ∫⁻ x, ENNReal.ofReal (f x) ∂ν) :
    μ ≤ D • ν := by
  have hopen : ∀ U : Set X, IsOpen U → μ U ≤ D * ν U := by
    intro U hU
    rw [hU.measure_eq_iSup_isCompact]
    refine iSup₂_le fun C hCU ↦ iSup_le fun hC ↦ ?_
    obtain ⟨f, h1, h0, hfc, hf01⟩ := exists_continuous_one_zero_of_isCompact hC
      hU.isClosed_compl (disjoint_compl_right_iff_subset.2 hCU)
    have hμ : μ C ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
      rw [← lintegral_indicator_one hC.measurableSet]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x ∈ C
      · rw [indicator_of_mem hx, h1 hx]
        simp
      · rw [indicator_of_notMem hx]
        exact zero_le
    have hν : ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≤ ν U := by
      rw [← lintegral_indicator_one hU.measurableSet]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
        exact ENNReal.ofReal_le_one.2 (hf01 x).2
      · rw [h0 hx]
        simp
    exact hμ.trans ((h f f.continuous hfc fun x ↦ (hf01 x).1).trans (by gcongr))
  refine Measure.le_iff.2 fun A _ ↦ ?_
  have : IsFiniteMeasure (D • ν) := inferInstance
  rw [A.measure_eq_iInf_isOpen (D • ν)]
  refine le_iInf₂ fun U hAU ↦ le_iInf fun hU ↦ (measure_mono hAU).trans ?_
  exact hopen U hU

/-! ## The limit of the Bergman measures -/

/-- The measure `d(x)^{-1/2} dx` on `Ω`, where `d(x)` is the distance to the boundary. -/
def boundaryMeasure (Ω : Set (Rn n)) : Measure (univ : Set (Rn n)) :=
  (domainMeasure Ω).withDensity fun x ↦ ENNReal.ofReal (√(infDist (x : Rn n) Ωᶜ))⁻¹

/-- A Lebesgue integral against `boundaryMeasure Ω`. -/
private lemma lintegral_boundaryMeasure {f : ↥(univ : Set (Rn n)) → ℝ} (hf : Continuous f) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂boundaryMeasure Ω =
      ∫⁻ y in Ω, ENNReal.ofReal (√(infDist y Ωᶜ))⁻¹ * ENNReal.ofReal (f ⟨y, mem_univ y⟩) := by
  set w : Rn n → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (√(infDist y Ωᶜ))⁻¹
  have hwm : Measurable w :=
    ENNReal.measurable_ofReal.comp (continuous_infDist_pt _).measurable.sqrt.inv
  have hdens : Measurable fun x : ↥(univ : Set (Rn n)) ↦ w x := hwm.comp measurable_subtypeVal
  have hfm : Measurable fun x ↦ ENNReal.ofReal (f x) :=
    ENNReal.measurable_ofReal.comp hf.measurable
  refine (lintegral_withDensity_eq_lintegral_mul (domainMeasure Ω) hdens hfm).trans ?_
  rw [← lintegral_domainMeasure fun y ↦ w y * ENNReal.ofReal (f ⟨y, mem_univ y⟩)]
  rfl

/-- The convergence of the Bergman measures, written with Lebesgue integrals over `Ω`. -/
private lemma tendsto_lintegral_kernel (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel univ (domainMeasure Ω) (fun _ ↦ 0) K)
    {μeq : Measure (univ : Set (Rn n))} [IsProbabilityMeasure μeq]
    (hlim : BergmanConvergence univ (domainMeasure Ω) (fun _ ↦ 0) K μeq)
    {f : ↥(univ : Set (Rn n)) → ℝ} (hf : Continuous f) (hfs : HasCompactSupport f)
    (hf0 : ∀ x, 0 ≤ f x) :
    Tendsto (fun k ↦ ENNReal.ofReal (dimPoly (univ : Set (Rn n)) k : ℝ)⁻¹ *
        ∫⁻ y in Ω, ENNReal.ofReal (f ⟨y, mem_univ y⟩ * K k ⟨y, mem_univ y⟩ ⟨y, mem_univ y⟩))
      atTop (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂μeq)) := by
  set F : Rn n → ℝ := fun y ↦ f ⟨y, mem_univ y⟩
  have hFc : Continuous F := hf.comp (continuous_id.subtype_mk fun x : Rn n ↦ mem_univ x)
  have heq : ENNReal.ofReal (∫ x, f x ∂μeq) = ∫⁻ x, ENNReal.ofReal (f x) ∂μeq :=
    ofReal_integral_eq_lintegral_ofReal (hf.integrable_of_hasCompactSupport hfs)
      (ae_of_all _ hf0)
  have htend := ENNReal.tendsto_ofReal (hlim f hf hfs)
  rw [heq] at htend
  set a : ℕ → ℝ := fun k ↦ (dimPoly (univ : Set (Rn n)) k : ℝ)⁻¹ *
    ∫ x, f x * K k x x ∂weightedMeasure (domainMeasure Ω) (fun _ ↦ 0) k with ha
  set g : ℕ → Rn n → ℝ := fun k y ↦ K k ⟨y, mem_univ y⟩ ⟨y, mem_univ y⟩
  have haeq : ∀ k, ENNReal.ofReal (a k) =
      ENNReal.ofReal (dimPoly (univ : Set (Rn n)) k : ℝ)⁻¹ *
        ∫⁻ y in Ω, ENNReal.ofReal (F y * g k y) := by
    intro k
    have h1 : ∫ x, f x * K k x x ∂weightedMeasure (domainMeasure Ω) (fun _ ↦ 0) k =
        ∫ y in Ω, F y * g k y := by
      have h0 : weightedMeasure (domainMeasure Ω) (fun _ ↦ 0) k = domainMeasure Ω := by
        simp [weightedMeasure]
      rw [h0, ← integral_domainMeasure]
    have h2 : IntegrableOn (fun y ↦ F y * g k y) Ω :=
      hΩ.integrableOn (hFc.mul (hΩ.continuous_diag hK k))
    simp only [ha, h1]
    rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal h2
      (ae_of_all _ fun y ↦ mul_nonneg (hf0 _)
        ((hK.isKernel_domainMeasure k).diag_nonneg _))]
  exact htend.congr haeq

/-- The limit of the Bergman measures is at most a multiple of `boundaryMeasure Ω`. -/
private lemma exists_limit_le (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel univ (domainMeasure Ω) (fun _ ↦ 0) K)
    {μeq : Measure (univ : Set (Rn n))} [IsProbabilityMeasure μeq]
    (hlim : BergmanConvergence univ (domainMeasure Ω) (fun _ ↦ 0) K μeq) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : ↥(univ : Set (Rn n)) → ℝ, Continuous f → HasCompactSupport f →
      (∀ x, 0 ≤ f x) → ∫⁻ x, ENNReal.ofReal (f x) ∂μeq ≤
        ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (f x) ∂boundaryMeasure Ω := by
  obtain ⟨C, hC0, hC⟩ := hΩ.exists_kernel_bounds hn hK
  refine ⟨n.factorial * C, by positivity, fun f hf hfs hf0 ↦ ?_⟩
  set F : Rn n → ℝ := fun y ↦ f ⟨y, mem_univ y⟩
  have hFc : Continuous F := hf.comp (continuous_id.subtype_mk fun x : Rn n ↦ mem_univ x)
  set w : Rn n → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (√(infDist y Ωᶜ))⁻¹ with hw
  have hwm : Measurable w :=
    ENNReal.measurable_ofReal.comp (continuous_infDist_pt _).measurable.sqrt.inv
  have hgm : Measurable fun y ↦ w y * ENNReal.ofReal (F y) :=
    hwm.mul (ENNReal.measurable_ofReal.comp hFc.measurable)
  set g : ℕ → Rn n → ℝ := fun k y ↦ K k ⟨y, mem_univ y⟩ ⟨y, mem_univ y⟩
  have htend := tendsto_lintegral_kernel hΩ hK hlim hf hfs hf0
  have hbdry : ∫⁻ x, ENNReal.ofReal (f x) ∂boundaryMeasure Ω =
      ∫⁻ y in Ω, w y * ENNReal.ofReal (F y) := lintegral_boundaryMeasure hf
  refine le_of_tendsto htend (eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩)
  have hNk : (0 : ℝ) < dimPoly (univ : Set (Rn n)) k :=
    Nat.cast_pos.2 (dimPoly_pos univ_nonempty k)
  have h1 : ∫⁻ y in Ω, ENNReal.ofReal (F y * g k y) ≤
      ENNReal.ofReal (C * (k : ℝ) ^ n) * ∫⁻ y in Ω, w y * ENNReal.ofReal (F y) := by
    rw [← lintegral_const_mul _ hgm]
    refine setLIntegral_mono' hΩ.isOpen.measurableSet fun y hy ↦ ?_
    have h2 : g k y ≤ C * (k : ℝ) ^ n * (√(infDist y Ωᶜ))⁻¹ := by
      refine (hC k hk ⟨y, mem_univ y⟩ hy).2.trans ?_
      rw [mul_assoc, ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) hC0.le
    simp only [hw]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_comm (F y)]
    exact mul_le_mul_of_nonneg_right h2 (hf0 _)
  rw [hbdry]
  refine (mul_le_mul_right h1 _).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [inv_mul_le_iff₀ hNk]
  have h3 := mul_le_mul_of_nonneg_right (dimPoly_univ_bounds (n := n) hk).1 hC0.le
  exact (mul_comm _ _).le.trans (h3.trans_eq (by ring))

/-- A multiple of `boundaryMeasure Ω` is at most the limit of the Bergman measures. -/
private lemma exists_le_limit (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel univ (domainMeasure Ω) (fun _ ↦ 0) K)
    {μeq : Measure (univ : Set (Rn n))} [IsProbabilityMeasure μeq]
    (hlim : BergmanConvergence univ (domainMeasure Ω) (fun _ ↦ 0) K μeq) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : ↥(univ : Set (Rn n)) → ℝ, Continuous f → HasCompactSupport f →
      (∀ x, 0 ≤ f x) → ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (f x) ∂boundaryMeasure Ω ≤
        ∫⁻ x, ENNReal.ofReal (f x) ∂μeq := by
  obtain ⟨C, hC0, hC⟩ := hΩ.exists_kernel_bounds hn hK
  set c2 : ℝ := (C * 2 ^ n)⁻¹ with hc2
  have hc20 : 0 < c2 := by positivity
  refine ⟨c2, hc20, fun f hf hfs hf0 ↦ ?_⟩
  set F : Rn n → ℝ := fun y ↦ f ⟨y, mem_univ y⟩
  have hFc : Continuous F := hf.comp (continuous_id.subtype_mk fun x : Rn n ↦ mem_univ x)
  set w : Rn n → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (√(infDist y Ωᶜ))⁻¹
  have hwm : Measurable w :=
    ENNReal.measurable_ofReal.comp (continuous_infDist_pt _).measurable.sqrt.inv
  set g : ℕ → Rn n → ℝ := fun k y ↦ K k ⟨y, mem_univ y⟩ ⟨y, mem_univ y⟩
  have htend := tendsto_lintegral_kernel hΩ hK hlim hf hfs hf0
  have hbdry : ∫⁻ x, ENNReal.ofReal (f x) ∂boundaryMeasure Ω =
      ∫⁻ y in Ω, w y * ENNReal.ofReal (F y) := lintegral_boundaryMeasure hf
  set v : ℕ → Rn n → ℝ≥0∞ := fun j y ↦
    min (w y) j * ENNReal.ofReal (F y) with hv
  have hvm : ∀ j, Measurable (v j) := fun j ↦
    (hwm.min measurable_const).mul (ENNReal.measurable_ofReal.comp hFc.measurable)
  have hmono : Monotone v := fun i j hij y ↦
    mul_le_mul_left (min_le_min le_rfl (by exact_mod_cast hij)) _
  have hsup : ∫⁻ y in Ω, w y * ENNReal.ofReal (F y) = ⨆ j, ∫⁻ y in Ω, v j y := by
    rw [← lintegral_iSup hvm hmono]
    refine lintegral_congr fun y ↦ ?_
    simp only [hv]
    rw [← ENNReal.iSup_mul]
    congr 1
    refine le_antisymm ?_ (iSup_le fun j ↦ min_le_left _ _)
    obtain ⟨j, hj⟩ := ENNReal.exists_nat_gt (show w y ≠ (⊤ : ℝ≥0∞) from ENNReal.ofReal_ne_top)
    exact le_iSup_of_le j (le_min le_rfl hj.le)
  have hj : ∀ j : ℕ, ENNReal.ofReal c2 * ∫⁻ y in Ω, v j y ≤
      ∫⁻ x, ENNReal.ofReal (f x) ∂μeq := by
    intro j
    refine ge_of_tendsto htend (eventually_atTop.2 ⟨max j 1, fun k hk ↦ ?_⟩)
    have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
    have hjk : j ≤ k := le_trans (le_max_left _ _) hk
    have hNk : (0 : ℝ) < dimPoly (univ : Set (Rn n)) k :=
      Nat.cast_pos.2 (dimPoly_pos univ_nonempty k)
    have h1 : ENNReal.ofReal (C⁻¹ * (k : ℝ) ^ n) * ∫⁻ y in Ω, v j y ≤
        ∫⁻ y in Ω, ENNReal.ofReal (F y * g k y) := by
      rw [← lintegral_const_mul _ (hvm j)]
      refine setLIntegral_mono' hΩ.isOpen.measurableSet fun y hy ↦ ?_
      have h2 : C⁻¹ * (k : ℝ) ^ n * min (√(infDist y Ωᶜ))⁻¹ k ≤ g k y := by
        refine le_trans (le_of_eq ?_) (hC k hk1 ⟨y, mem_univ y⟩ hy).1
        rw [mul_assoc, mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ n),
          ← div_eq_mul_inv, ← pow_succ]
      have h3 : min (w y) j ≤ ENNReal.ofReal (min (√(infDist y Ωᶜ))⁻¹ k) := by
        rw [ENNReal.ofReal_min, ENNReal.ofReal_natCast]
        exact min_le_min le_rfl (by exact_mod_cast hjk)
      simp only [hv]
      refine (mul_le_mul_right (mul_le_mul_left h3 _) _).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_comm (F y)]
      exact mul_le_mul_of_nonneg_right h2 (hf0 _)
    refine le_trans ?_ (mul_le_mul_right h1 _)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [le_inv_mul_iff₀ hNk, hc2]
    have h5 := (dimPoly_univ_bounds (n := n) hk1).2
    refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans_eq ?_
    field_simp
  rw [hbdry, hsup, ENNReal.mul_iSup]
  exact iSup_le hj

/-- The measure `boundaryMeasure Ω` is finite, by the lower bound for the limit. -/
private lemma isFiniteMeasure_boundaryMeasure (hΩ : IsSmoothConvexDomain Ω)
    {μeq : Measure (univ : Set (Rn n))} [IsProbabilityMeasure μeq] {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ f : ↥(univ : Set (Rn n)) → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (f x) ∂boundaryMeasure Ω ≤
        ∫⁻ x, ENNReal.ofReal (f x) ∂μeq) :
    IsFiniteMeasure (boundaryMeasure Ω) := by
  have : LocallyCompactSpace (univ : Set (Rn n)) := isOpen_univ.locallyCompactSpace
  obtain ⟨f, h1, -, hfc, hf01⟩ := exists_continuous_one_zero_of_isCompact
    hΩ.isCompact_preimage_closure isClosed_empty (disjoint_empty _)
  have h2 := hc f f.continuous hfc fun x ↦ (hf01 x).1
  have h3 : boundaryMeasure Ω univ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂boundaryMeasure Ω := by
    rw [← lintegral_one]
    refine lintegral_mono_ae ?_
    have h4 : ∀ᵐ x ∂domainMeasure Ω, x ∈ (Subtype.val ⁻¹' closure Ω : Set (univ : Set (Rn n))) :=
      mem_ae_iff.2 (domainMeasure_compl_closure Ω)
    refine (withDensity_absolutelyContinuous _ _).ae_le (h4.mono fun x hx ↦ ?_)
    rw [h1 hx, Pi.one_apply, ENNReal.ofReal_one]
  have h5 : ∫⁻ x, ENNReal.ofReal (f x) ∂μeq ≤ 1 := by
    refine (lintegral_mono fun x ↦ ENNReal.ofReal_le_one.2 (hf01 x).2).trans ?_
    rw [lintegral_one, measure_univ]
  have h6 : ENNReal.ofReal c * boundaryMeasure Ω univ ≤ 1 :=
    (mul_le_mul_right h3 _).trans (h2.trans h5)
  refine ⟨lt_top_iff_ne_top.2 fun htop ↦ ?_⟩
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc0).ne'] at h6
  exact absurd h6 (by simp)

/-- A weak limit of the Bergman measures is comparable to `d(x)^{-1/2} dx`, as the paper says
before Theorem 4. -/
theorem IsSmoothConvexDomain.exists_limit_bounds (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel univ (domainMeasure Ω) (fun _ ↦ 0) K)
    {μeq : Measure (univ : Set (Rn n))} [IsProbabilityMeasure μeq]
    (hlim : BergmanConvergence univ (domainMeasure Ω) (fun _ ↦ 0) K μeq) :
    ∃ D : ℝ≥0, 0 < D ∧ μeq ≤ D • boundaryMeasure Ω ∧ boundaryMeasure Ω ≤ D • μeq := by
  obtain ⟨c1, hc10, h1⟩ := exists_limit_le hn hΩ hK hlim
  obtain ⟨c2, hc20, h2⟩ := exists_le_limit hn hΩ hK hlim
  have : LocallyCompactSpace (univ : Set (Rn n)) := isOpen_univ.locallyCompactSpace
  have : IsFiniteMeasure (domainMeasure Ω) := hΩ.isWeightedMeasure.isFiniteMeasure
  have := isFiniteMeasure_boundaryMeasure hΩ hc20 h2
  set D : ℝ≥0 := (max c1 c2⁻¹).toNNReal
  have hD0 : 0 < D := Real.toNNReal_pos.2 (lt_max_of_lt_left hc10)
  refine ⟨D, hD0, measure_le_of_lintegral_le D fun f hf hfs hf0 ↦ ?_,
    measure_le_of_lintegral_le D fun f hf hfs hf0 ↦ ?_⟩
  · exact (h1 f hf hfs hf0).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
  · have h3 : ∫⁻ x, ENNReal.ofReal (f x) ∂boundaryMeasure Ω ≤
        ENNReal.ofReal c2⁻¹ * ∫⁻ x, ENNReal.ofReal (f x) ∂μeq := by
      rw [ENNReal.ofReal_inv_of_pos hc20]
      refine le_trans (le_of_eq ?_) (mul_le_mul_right (h2 f hf hfs hf0) _)
      rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hc20).ne'
        ENNReal.ofReal_ne_top, one_mul]
    exact h3.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)

end RealSampling
