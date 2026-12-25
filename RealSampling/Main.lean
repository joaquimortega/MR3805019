/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Estimates.Nets
public import RealSampling.Estimates.Separation
public import RealSampling.Hilbert.Sampling
public import RealSampling.Hilbert.Interpolation
public import RealSampling.Convex.Domain
public import RealSampling.Convex.Equilibrium
public import RealSampling.Variety.CompactSmooth
public import RealSampling.Variety.Convergence

/-!
# Main theorems

Theorems 1–5 of the paper. The parts that mention the equilibrium measure use the theorem of Berman,
Boucksom and Witt Nyström, which is proved for all real algebraic varieties
(`bermanBoucksomWittNystrom`) and, in a simpler way, for the convex domains of Theorem 4
(`IsSmoothConvexDomain.bermanBoucksomWittNystrom`). For compact smooth varieties the equilibrium
measure exists and is unique, and `theorem2_exists` and `theorem5_exists` do not assume it.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ}

/-- An algebraic set is closed. -/
private theorem isClosed_of_isAlgebraicSet {M : Set (Rn m)} (hM : IsAlgebraicSet M) :
    IsClosed M := by
  obtain ⟨S, hS⟩ := hM
  have h : M = ⋂ p ∈ S, {x : Rn m | MvPolynomial.eval (fun i ↦ x i) p = 0} := by
    conv_lhs => rw [hS]
    ext x
    simp
  rw [h]
  refine isClosed_biInter fun p _ ↦ isClosed_eq ?_ continuous_const
  exact (MvPolynomial.continuous_eval p).comp
    (continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i)

/-- A set that is null for a measure which dominates `μ` up to a constant is `μ`-null. -/
private theorem measure_eq_zero_of_le_smul {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {D : ℝ≥0} (h : μ ≤ D • ν) {A : Set X} (hA : ν A = 0) : μ A = 0 :=
  le_antisymm ((h A).trans_eq (by simp [hA])) zero_le

/-- The space `ℝⁿ` is an algebraic variety of dimension at most `n`. -/
private theorem hasAlgebraicDimLE_univ (n : ℕ) : HasAlgebraicDimLE n (univ : Set (Rn n)) := by
  refine hasAlgebraicDimLE_iff.2 ⟨((n : ℝ) + 1) ^ n, fun k hk ↦ ?_⟩
  have h1 : dimPoly (univ : Set (Rn n)) k ≤
      Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin n) ℝ k) :=
    Submodule.finrank_map_le _ _
  rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin] at h1
  have h2 : dimPoly (univ : Set (Rn n)) k ≤ ((n + 1) * k) ^ n := by
    refine h1.trans ?_
    refine (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ?_ n)
    have : n ≤ n * k := Nat.le_mul_of_pos_right _ hk
    rw [add_one_mul]
    omega
  rw [← mul_pow]
  exact_mod_cast h2

/-- The reproducing kernels of the spaces `H_k(M)` exist and are unique: the hypothesis
`IsPolyKernel` of the theorems fixes the notation. -/
theorem exists_isPolyKernel {M : Set (Rn m)} {μ : Measure M} {φ : M → ℝ}
    (hμ : IsWeightedMeasure M μ φ) : ∃! K : ℕ → M → M → ℝ, IsPolyKernel M μ φ K := by
  have h : ∀ k, IsL2Space (polySpace M k) (weightedMeasure μ φ k) := fun k ↦ hμ.isL2Space k k
  choose K hK using fun k ↦ exists_isKernel (h k)
  exact ⟨K, hK, fun K' hK' ↦ funext fun k ↦ (hK' k).unique (h k) (hK k)⟩

/-- **Theorem 1.** Let `M` be a real algebraic variety of dimension `n` and `(μ, φ)` a weighted
measure with the Bernstein–Markov property. If `Λ` is sampling, then
`lim inf N_k⁻¹ ∑_{λ ∈ Λ_k} δ_λ ≥ μeq`, where `μeq` is the normalized equilibrium measure. The
moderate growth (2.2) is not needed. -/
theorem theorem1 {M : Set (Rn m)} (hM : IsAlgebraicSet M) (ha : HasAlgebraicDimLE n M)
    {μ : Measure M} {φ : M → ℝ} (hμ : IsWeightedMeasure M μ φ)
    {K : ℕ → M → M → ℝ} (hK : IsPolyKernel M μ φ K)
    (hBM : BernsteinMarkov μ φ K)
    {ν : Measure M} (hν : IsEquilibriumMeasure n M μ.support φ ν) {Λ : ℕ → Finset M}
    (hΛ : IsSampling M μ φ K Λ) :
    LiminfGE (fun k ↦ countingMeasure (dimPoly M k) (Λ k)) ((ν univ)⁻¹ • ν) := by
  have := hν.isFiniteMeasure
  have : NeZero ν := ⟨hν.ne_zero⟩
  exact hΛ.liminfGE (isClosed_of_isAlgebraicSet hM) hμ hK
    (bermanBoucksomWittNystrom n M μ φ K ha hμ hK hBM ν hν)

/-- **Theorem 2.** Let `M` be compact, smooth of dimension `n` and algebraic, and `μ` a volume
form. Then `kⁿ / C ≤ K_k(x, x) ≤ C kⁿ`, the measure is non-degenerate, it has the Bernstein–Markov
property and moderate growth. -/
theorem theorem2_kernel {M : Set (Rn m)} (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) {μ : Measure M} (hμ : IsVolumeForm n M μ) {K : ℕ → M → M → ℝ}
    (hK : IsPolyKernel M μ (fun _ ↦ 0) K) :
    (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x,
        C⁻¹ * (k : ℝ) ^ n ≤ K k x x ∧ K k x x ≤ C * (k : ℝ) ^ n) ∧
      IsWeightedMeasure M μ (fun _ ↦ 0) ∧ BernsteinMarkov μ (fun _ ↦ 0) K ∧ ModerateGrowth μ K := by
  exact ⟨hμ.exists_kernel_bounds hM hs ha hK, hμ.isWeightedMeasure hM hs,
    hμ.bernsteinMarkov hM hs ha hK, hμ.moderateGrowth hM hs ha hK⟩

/-- The estimates (2.4) of Proposition 7: the normalized equilibrium measure of `M` is comparable to
its volume. -/
theorem exists_equilibrium_bounds {M : Set (Rn m)} (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) {μ : Measure M} (hμ : IsVolumeForm n M μ) {K : ℕ → M → M → ℝ}
    (hK : IsPolyKernel M μ (fun _ ↦ 0) K)
    {ν : Measure M} (hν : IsEquilibriumMeasure n M univ (fun _ ↦ 0) ν) :
    ∃ D : ℝ≥0, 0 < D ∧ (ν univ)⁻¹ • ν ≤ D • vol n M ∧ vol n M ≤ D • ((ν univ)⁻¹ • ν) := by
  have := hν.isFiniteMeasure
  have : NeZero ν := ⟨hν.ne_zero⟩
  rw [← hμ.support_eq hM hs] at hν
  exact hμ.exists_limit_bounds hM hs ha hK
    (bermanBoucksomWittNystrom n M μ _ K ha (hμ.isWeightedMeasure hM hs) hK
      (hμ.bernsteinMarkov hM hs ha hK) ν hν)

/-- **Theorem 2**, the pluripotential Nyquist bound (1.3). -/
theorem theorem2_density {M : Set (Rn m)} (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) {μ : Measure M} (hμ : IsVolumeForm n M μ) {K : ℕ → M → M → ℝ}
    (hK : IsPolyKernel M μ (fun _ ↦ 0) K)
    {ν : Measure M} (hν : IsEquilibriumMeasure n M univ (fun _ ↦ 0) ν) {Λ : ℕ → Finset M}
    (hΛ : IsSampling M μ (fun _ ↦ 0) K Λ) :
    LiminfGE (fun k ↦ countingMeasure (dimPoly M k) (Λ k)) ((ν univ)⁻¹ • ν) ∧
      ∀ Ω : Set M, vol n M (frontier Ω) = 0 →
        ν Ω / ν univ ≤ liminf (fun k ↦ (((Λ k : Set M) ∩ Ω).ncard : ℝ≥0∞) / dimPoly M k) atTop := by
  have := hν.isFiniteMeasure
  have : NeZero ν := ⟨hν.ne_zero⟩
  obtain ⟨D, -, hle, -⟩ := exists_equilibrium_bounds hM hs ha hμ hK hν
  rw [← hμ.support_eq hM hs] at hν
  have h : LiminfGE (fun k ↦ countingMeasure (dimPoly M k) (Λ k)) ((ν univ)⁻¹ • ν) :=
    hΛ.liminfGE hM.isClosed (hμ.isWeightedMeasure hM hs) hK
      (bermanBoucksomWittNystrom n M μ _ K ha (hμ.isWeightedMeasure hM hs) hK
        (hμ.bernsteinMarkov hM hs ha hK) ν hν)
  refine ⟨h, fun Ω hΩ ↦ ?_⟩
  have h' := h.measure_le_of_frontier (measure_eq_zero_of_le_smul hle hΩ)
  simpa only [countingMeasure_apply, smul_apply, smul_eq_mul,
    ← ENNReal.div_eq_inv_mul] using h'

/-- **Theorem 3.** For a compact smooth submanifold `M` of dimension `n` the following are
equivalent: `M` is algebraic, that is, contained in an algebraic set of dimension `n`; `M` satisfies
a Bernstein inequality in `L^q` for some `q`, or for all `q`; there is a uniformly separated
sequence of finite sets with Marcinkiewicz–Zygmund inequalities in `L^q` for some `q`, or for all
`q`. (An `n`-dimensional submanifold that is a set of zeros of polynomials is algebraic in this
sense; this known fact is not proved here.) -/
theorem theorem3 {M : Set (Rn m)} (hM : IsCompact M) (hs : IsSmoothSubmanifold n M) :
    List.TFAE [HasAlgebraicDimLE n M,
      ∃ q : ℝ≥0∞, 1 ≤ q ∧ BernsteinInequality n M q,
      ∀ q : ℝ≥0∞, 1 ≤ q → BernsteinInequality n M q,
      ∃ Λ : ℕ → Finset M, UniformlySeparated Λ ∧ ∃ q : ℝ, 1 ≤ q ∧ IsMZ n M q Λ,
      ∃ Λ : ℕ → Finset M, UniformlySeparated Λ ∧ ∀ q : ℝ, 1 ≤ q → IsMZ n M q Λ] := by
  tfae_have 1 → 3 := fun ha _ hq ↦ theorem9 hM hs ha hq
  tfae_have 3 → 2 := fun h ↦ ⟨1, le_rfl, h 1 le_rfl⟩
  tfae_have 2 → 1 := fun ⟨_, hq, h⟩ ↦ theorem11 hM hs hq h
  tfae_have 1 → 5 := by
    intro ha
    obtain ⟨C, hC⟩ := exists_isNet hM hs
    obtain ⟨ε₀, hε₀, h⟩ := proposition16 hM hs ha C
    have hε : 0 < min 1 (ε₀ / 2) := lt_min one_pos (half_pos hε₀)
    obtain ⟨Λ, hΛ⟩ := hC _ hε (min_le_left _ _)
    exact ⟨Λ, hΛ.1, h _ hε ((min_le_right _ _).trans_lt (half_lt_self hε₀)) Λ hΛ⟩
  tfae_have 5 → 4 := fun ⟨Λ, hsep, h⟩ ↦ ⟨Λ, hsep, 1, le_rfl, h 1 le_rfl⟩
  tfae_have 4 → 1 := fun ⟨_, hsep, _, hq, h⟩ ↦ IsMZ.hasAlgebraicDimLE hM hs hq hsep h
  tfae_finish

/-- **Theorem 4.** Let `Ω` be a smoothly bounded convex domain in `ℝⁿ` and `d(x)` the distance to
the boundary. Then `K_k(x, x)` is comparable to `min (kⁿ / √d(x)) k^{n+1}`, and Lebesgue measure
on `Ω` has the Bernstein–Markov property and moderate growth. -/
theorem theorem4_kernel (hn : 1 ≤ n) {Ω : Set (Rn n)} (hΩ : IsSmoothConvexDomain Ω)
    {K : ℕ → ↥(univ : Set (Rn n)) → ↥(univ : Set (Rn n)) → ℝ}
    (hK : IsPolyKernel univ (domainMeasure Ω) (fun _ ↦ 0) K) :
    (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x : (univ : Set (Rn n)), (x : Rn n) ∈ Ω →
      C⁻¹ * min ((k : ℝ) ^ n / √(infDist (x : Rn n) Ωᶜ)) ((k : ℝ) ^ (n + 1)) ≤ K k x x ∧
        K k x x ≤ C * min ((k : ℝ) ^ n / √(infDist (x : Rn n) Ωᶜ)) ((k : ℝ) ^ (n + 1))) ∧
      BernsteinMarkov (domainMeasure Ω) (fun _ ↦ 0) K ∧ ModerateGrowth (domainMeasure Ω) K := by
  exact ⟨hΩ.exists_kernel_bounds hn hK, hΩ.bernsteinMarkov hn hK, hΩ.moderateGrowth hn hK⟩

/-- The normalized equilibrium measure of a smoothly bounded convex domain is comparable to
`d(x)^{-1/2} dx`. -/
theorem exists_equilibrium_bounds_convex (hn : 1 ≤ n) {Ω : Set (Rn n)} (hΩ : IsSmoothConvexDomain Ω)
    {K : ℕ → ↥(univ : Set (Rn n)) → ↥(univ : Set (Rn n)) → ℝ}
    (hK : IsPolyKernel univ (domainMeasure Ω) (fun _ ↦ 0) K)
    {ν : Measure (univ : Set (Rn n))}
    (hν : IsEquilibriumMeasure n univ (domainMeasure Ω).support (fun _ ↦ 0) ν) :
    ∃ D : ℝ≥0, 0 < D ∧ (ν univ)⁻¹ • ν ≤ D • boundaryMeasure Ω ∧
      boundaryMeasure Ω ≤ D • ((ν univ)⁻¹ • ν) := by
  have := hν.isFiniteMeasure
  have : NeZero ν := ⟨hν.ne_zero⟩
  exact hΩ.exists_limit_bounds hn hK (hΩ.bermanBoucksomWittNystrom (hasAlgebraicDimLE_univ n)
    hΩ.isWeightedMeasure hK (hΩ.bernsteinMarkov hn hK) ν hν)

/-- **Theorem 4**, the density of the sampling sequences. -/
theorem theorem4_density (hn : 1 ≤ n) {Ω : Set (Rn n)} (hΩ : IsSmoothConvexDomain Ω)
    {K : ℕ → ↥(univ : Set (Rn n)) → ↥(univ : Set (Rn n)) → ℝ}
    (hK : IsPolyKernel univ (domainMeasure Ω) (fun _ ↦ 0) K)
    {ν : Measure (univ : Set (Rn n))}
    (hν : IsEquilibriumMeasure n univ (domainMeasure Ω).support (fun _ ↦ 0) ν)
    {Λ : ℕ → Finset (univ : Set (Rn n))}
    (hΛ : IsSampling univ (domainMeasure Ω) (fun _ ↦ 0) K Λ) :
    LiminfGE (fun k ↦ countingMeasure (dimPoly (univ : Set (Rn n)) k) (Λ k)) ((ν univ)⁻¹ • ν) ∧
      ∀ A : Set (univ : Set (Rn n)), domainMeasure Ω (frontier A) = 0 →
        ν A / ν univ ≤ liminf (fun k ↦ (((Λ k : Set (univ : Set (Rn n))) ∩ A).ncard : ℝ≥0∞) /
          dimPoly (univ : Set (Rn n)) k) atTop := by
  have := hν.isFiniteMeasure
  have : NeZero ν := ⟨hν.ne_zero⟩
  obtain ⟨D, -, hle, -⟩ := exists_equilibrium_bounds_convex hn hΩ hK hν
  have h : LiminfGE (fun k ↦ countingMeasure (dimPoly (univ : Set (Rn n)) k) (Λ k))
      ((ν univ)⁻¹ • ν) :=
    hΛ.liminfGE isClosed_univ hΩ.isWeightedMeasure hK
      (hΩ.bermanBoucksomWittNystrom (hasAlgebraicDimLE_univ n) hΩ.isWeightedMeasure hK
        (hΩ.bernsteinMarkov hn hK) ν hν)
  refine ⟨h, fun A hA ↦ ?_⟩
  have hA' : boundaryMeasure Ω (frontier A) = 0 := withDensity_absolutelyContinuous _ _ hA
  have h' := h.measure_le_of_frontier (measure_eq_zero_of_le_smul hle hA')
  simpa only [countingMeasure_apply, smul_apply, smul_eq_mul,
    ← ENNReal.div_eq_inv_mul] using h'

/-- **Theorem 5.** Let `M` be compact, smooth of dimension `n` and algebraic, and `μ` a volume
form. If `Λ` is interpolating, then `lim sup N_k⁻¹ ∑_{λ ∈ Λ_k} δ_λ ≤ μeq`. -/
theorem theorem5 {M : Set (Rn m)} (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) {μ : Measure M} (hμ : IsVolumeForm n M μ) {K : ℕ → M → M → ℝ}
    (hK : IsPolyKernel M μ (fun _ ↦ 0) K)
    {ν : Measure M} (hν : IsEquilibriumMeasure n M univ (fun _ ↦ 0) ν) {Λ : ℕ → Finset M}
    (hΛ : IsInterpolating M μ (fun _ ↦ 0) K Λ) :
    LimsupLE (fun k ↦ countingMeasure (dimPoly M k) (Λ k)) ((ν univ)⁻¹ • ν) ∧
      ∀ Ω : Set M, vol n M (frontier Ω) = 0 →
        limsup (fun k ↦ (((Λ k : Set M) ∩ Ω).ncard : ℝ≥0∞) / dimPoly M k) atTop ≤ ν Ω / ν univ := by
  have := hν.isFiniteMeasure
  have : NeZero ν := ⟨hν.ne_zero⟩
  obtain ⟨D, -, hle, -⟩ := exists_equilibrium_bounds hM hs ha hμ hK hν
  rw [← hμ.support_eq hM hs] at hν
  have hw := hμ.isWeightedMeasure hM hs
  -- the Plancherel–Pólya inequality in degree `k + 1` comes from Proposition 15 and Corollary 13
  obtain ⟨C, hC⟩ := hΛ.exists_abs_le_of_bessel hw hK (hΛ.exists_sum_le_succ hM hs ha hμ hK)
  have h2 : ∀ k : ℕ, 2 ≤ k → ∃ κ : M → ℝ, (∀ x, 0 ≤ κ x ∧ κ x ≤ K k x x) ∧
      Integrable κ (weightedMeasure μ (fun _ ↦ 0) k) ∧ ∀ (f : M → ℝ) (L B : ℝ≥0),
        LipschitzWith L f → (∀ x, |f x| ≤ B) →
          |(dimPoly M k : ℝ)⁻¹ * ∑ a ∈ Λ k, f a -
              (dimPoly M k : ℝ)⁻¹ * ∫ x, f x * κ x ∂weightedMeasure μ (fun _ ↦ 0) k| ≤
            max C 0 * (L + B) / √k := by
    intro k hk
    obtain ⟨κ, h0, hi, hκ⟩ := hC k (one_le_two.trans hk)
    refine ⟨κ, h0, hi, fun f L B hL _ ↦ (hκ f L hL).trans ?_⟩
    gcongr
    · exact le_max_left C 0
    · exact le_add_of_nonneg_right B.property
  have h : LimsupLE (fun k ↦ countingMeasure (dimPoly M k) (Λ k)) ((ν univ)⁻¹ • ν) :=
    limsupLE_of_abs_le hM.isClosed hw hK h2
      (bermanBoucksomWittNystrom n M μ _ K ha hw hK (hμ.bernsteinMarkov hM hs ha hK) ν hν)
  refine ⟨h, fun Ω hΩ ↦ ?_⟩
  have h' := h.measure_le_of_frontier (measure_eq_zero_of_le_smul hle hΩ)
  simpa only [countingMeasure_apply, smul_apply, smul_eq_mul,
    ← ENNReal.div_eq_inv_mul] using h'

/-- **Theorem 5** for all the weighted measures with the Bernstein–Markov property. -/
theorem theorem5_general {M : Set (Rn m)} (hM : IsAlgebraicSet M) (ha : HasAlgebraicDimLE n M)
    {μ : Measure M} {φ : M → ℝ} (hμ : IsWeightedMeasure M μ φ)
    {K : ℕ → M → M → ℝ} (hK : IsPolyKernel M μ φ K)
    (hBM : BernsteinMarkov μ φ K)
    {ν : Measure M} (hν : IsEquilibriumMeasure n M μ.support φ ν) {Λ : ℕ → Finset M}
    (hΛ : IsInterpolating M μ φ K Λ) :
    LimsupLE (fun k ↦ countingMeasure (dimPoly M k) (Λ k)) ((ν univ)⁻¹ • ν) := by
  have := hν.isFiniteMeasure
  have : NeZero ν := ⟨hν.ne_zero⟩
  obtain ⟨C, hC⟩ := hΛ.exists_abs_le hμ hK
  exact limsupLE_of_abs_le (isClosed_of_isAlgebraicSet hM) hμ hK hC
    (bermanBoucksomWittNystrom n M μ φ K ha hμ hK hBM ν hν)

/-- **Theorem 2, with the equilibrium measure.** A compact smooth algebraic variety has exactly one
equilibrium measure `ν`; its normalization is comparable to the volume, and it is a lower bound for
the density of the sampling sequences. The measure does not depend on the volume form nor on the
kernels: `ν` is chosen before `μ` and `K`. -/
theorem theorem2_exists {M : Set (Rn m)} (hM : IsCompact M) (hMne : M.Nonempty)
    (hs : IsSmoothSubmanifold n M) (ha : HasAlgebraicDimLE n M) :
    ∃ ν : Measure M, (IsEquilibriumMeasure n M univ (fun _ ↦ 0) ν ∧
        ∀ ν' : Measure M, IsEquilibriumMeasure n M univ (fun _ ↦ 0) ν' → ν' = ν) ∧
      (∃ D : ℝ≥0, 0 < D ∧ (ν univ)⁻¹ • ν ≤ D • vol n M ∧ vol n M ≤ D • ((ν univ)⁻¹ • ν)) ∧
      ∀ (μ : Measure M) (K : ℕ → M → M → ℝ), IsVolumeForm n M μ →
        IsPolyKernel M μ (fun _ ↦ 0) K → ∀ Λ : ℕ → Finset M, IsSampling M μ (fun _ ↦ 0) K Λ →
          LiminfGE (fun k ↦ countingMeasure (dimPoly M k) (Λ k)) ((ν univ)⁻¹ • ν) ∧
            ∀ Ω : Set M, vol n M (frontier Ω) = 0 → ν Ω / ν univ ≤
              liminf (fun k ↦ (((Λ k : Set M) ∩ Ω).ncard : ℝ≥0∞) / dimPoly M k) atTop := by
  obtain ⟨ν, hν, hu⟩ := existsUnique_isEquilibriumMeasure hM hMne hs ha
  have hμ : IsVolumeForm n M (vol n M) := isVolumeForm_vol
  obtain ⟨K, hK, -⟩ := exists_isPolyKernel (hμ.isWeightedMeasure hM hs)
  exact ⟨ν, ⟨hν, hu⟩, exists_equilibrium_bounds hM hs ha hμ hK hν,
    fun _ _ hμ hK _ hΛ ↦ theorem2_density hM hs ha hμ hK hν hΛ⟩

/-- **Theorem 5, with the equilibrium measure.** A compact smooth algebraic variety has exactly one
equilibrium measure `ν`; its normalization is an upper bound for the density of the interpolating
sequences. The measure does not depend on the volume form nor on the kernels: `ν` is chosen before
`μ` and `K`. -/
theorem theorem5_exists {M : Set (Rn m)} (hM : IsCompact M) (hMne : M.Nonempty)
    (hs : IsSmoothSubmanifold n M) (ha : HasAlgebraicDimLE n M) :
    ∃ ν : Measure M, (IsEquilibriumMeasure n M univ (fun _ ↦ 0) ν ∧
        ∀ ν' : Measure M, IsEquilibriumMeasure n M univ (fun _ ↦ 0) ν' → ν' = ν) ∧
      ∀ (μ : Measure M) (K : ℕ → M → M → ℝ), IsVolumeForm n M μ →
        IsPolyKernel M μ (fun _ ↦ 0) K → ∀ Λ : ℕ → Finset M,
          IsInterpolating M μ (fun _ ↦ 0) K Λ →
            LimsupLE (fun k ↦ countingMeasure (dimPoly M k) (Λ k)) ((ν univ)⁻¹ • ν) ∧
              ∀ Ω : Set M, vol n M (frontier Ω) = 0 →
                limsup (fun k ↦ (((Λ k : Set M) ∩ Ω).ncard : ℝ≥0∞) / dimPoly M k) atTop ≤
                  ν Ω / ν univ := by
  obtain ⟨ν, hν, hu⟩ := existsUnique_isEquilibriumMeasure hM hMne hs ha
  exact ⟨ν, ⟨hν, hu⟩, fun _ _ hμ hK _ hΛ ↦ theorem5 hM hs ha hμ hK hν hΛ⟩

end RealSampling
