/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Convex.Ball
public import RealSampling.Convex.DomainGeometry
public import RealSampling.Hilbert.OffDiagonal

/-!
# The kernels of a smoothly bounded convex domain

The estimates (1.5) of Theorem 4 of Berman and Ortega-Cerdà,
`IsSmoothConvexDomain.exists_kernel_bounds`: the upper bound follows from the estimate for a ball
inside the domain, the lower bound from a peak polynomial on a cube. As consequences the kernels
have the Bernstein–Markov property and moderate growth. See `blueprint/M12_Convex.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {n : ℕ} {Ω : Set (Rn n)}
  {K : ℕ → ↥(univ : Set (Rn n)) → ↥(univ : Set (Rn n)) → ℝ}

private lemma weightedMeasure_zero {X : Type*} [MeasurableSpace X] (μ : Measure X) (k : ℕ) :
    weightedMeasure μ (fun _ ↦ 0) k = μ := by
  simp [weightedMeasure]

/-- The kernels of a domain, without the weight in the measure. -/
theorem IsPolyKernel.isKernel_domainMeasure
    (hK : IsPolyKernel univ (domainMeasure Ω) (fun _ ↦ 0) K) (k : ℕ) :
    IsKernel (polySpace univ k) (domainMeasure Ω) (K k) := by
  simpa only [weightedMeasure_zero] using hK k

/-- The polynomials of degree at most `k` form a space of functions in `L²(Ω)`. -/
private lemma IsSmoothConvexDomain.isL2Space (hΩ : IsSmoothConvexDomain Ω) (k : ℕ) :
    IsL2Space (polySpace (univ : Set (Rn n)) k) (domainMeasure Ω) := by
  simpa only [weightedMeasure_zero] using hΩ.isWeightedMeasure.isL2Space k 0

/-- The diagonal of the kernel is continuous. -/
theorem IsSmoothConvexDomain.continuous_diag (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel univ (domainMeasure Ω) (fun _ ↦ 0) K) (k : ℕ) :
    Continuous fun x : Rn n ↦ K k ⟨x, mem_univ x⟩ ⟨x, mem_univ x⟩ := by
  obtain ⟨e, he⟩ := (hΩ.isL2Space k).exists_isONB
  simp only [(hK.isKernel_domainMeasure k).eq_sum he]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  have h := (continuous_of_mem_polySpace (he.mem i)).comp
    (continuous_id.subtype_mk fun x : Rn n ↦ mem_univ x)
  exact h.mul h

/-- The kernel of the constants is a positive constant. -/
private lemma IsSmoothConvexDomain.exists_kernel_zero (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel univ (domainMeasure Ω) (fun _ ↦ 0) K) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, K 0 x x = c := by
  have hK0 := hK.isKernel_domainMeasure 0
  have hV := hΩ.isL2Space 0
  have hconst : ∀ x y z, K 0 x y = K 0 x z := by
    intro x y z
    obtain ⟨p, hp, h⟩ := mem_polySpace_iff.1 (hK0.mem x)
    rw [Nat.le_zero, MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hp
    rw [← h, polyFun_apply, polyFun_apply, hp, MvPolynomial.eval_C, MvPolynomial.eval_C]
  obtain ⟨x₀, -⟩ := hΩ.nonempty
  set z : (univ : Set (Rn n)) := ⟨x₀, mem_univ _⟩
  refine ⟨K 0 z z, ?_, fun x ↦ ?_⟩
  · exact hK0.diag_pos hV (const_mem_polySpace 1 0) (x := z) one_ne_zero
  · rw [hconst x x z, hK0.symm hV x z, hconst z x z]

/-- An inequality between continuous functions on `Ω` holds on the support of `domainMeasure Ω`. -/
private lemma le_of_mem_support_domainMeasure {f g : Rn n → ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ y ∈ Ω, f y ≤ g y) {x : (univ : Set (Rn n))}
    (hx : x ∈ (domainMeasure Ω).support) : f x ≤ g x :=
  closure_minimal (t := {y | f y ≤ g y}) h (isClosed_le hf hg)
    (support_domainMeasure_subset Ω hx)

/-! ## The estimates (1.5) -/

/-- The lower bound in (1.5), from a peak polynomial on a cube that contains the domain on one side
of a face. -/
private lemma exists_min_le_mul_kernel (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel univ (domainMeasure Ω) (fun _ ↦ 0) K) :
    ∃ L : ℝ, 0 < L ∧ ∀ k : ℕ, 1 ≤ k → ∀ x : (univ : Set (Rn n)), (x : Rn n) ∈ Ω →
      min ((k : ℝ) ^ n / √(infDist (x : Rn n) Ωᶜ)) ((k : ℝ) ^ (n + 1)) ≤ L * K k x x := by
  obtain ⟨B, hB0, hB⟩ := hΩ.isBounded.closure.exists_pos_norm_le
  obtain ⟨Cp, hCp0, hCp⟩ := exists_peak_cube hn (R := 2 * B) (by positivity)
  refine ⟨2 * Cp, by positivity, fun k hk x hx ↦ ?_⟩
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have hKk := hK.isKernel_domainMeasure k
  have hV := hΩ.isL2Space k
  set d := infDist (x : Rn n) Ωᶜ with hd
  have hd0 : 0 < d := hΩ.infDist_pos hn hx
  have hxB : ‖(x : Rn n)‖ ≤ B := hB _ (subset_closure hx)
  set v := K k x x
  have hv0 : 0 ≤ v := hKk.diag_nonneg x
  obtain ⟨b, ν, hν, hbcl, hxb, hsupp⟩ := hΩ.exists_support hn hx
  rw [← hd] at hxb
  have hbB : ‖b‖ ≤ B := hB _ hbcl
  have hdB : d ≤ 2 * B := by
    have h1 : ‖b - (x : Rn n)‖ = d := by
      rw [show b - (x : Rn n) = d • ν by rw [hxb]; abel, norm_smul, hν, mul_one,
        Real.norm_eq_abs, abs_of_pos hd0]
    have := norm_sub_le b (x : Rn n)
    linarith
  set m := min ((k : ℝ) ^ n / √d) ((k : ℝ) ^ (n + 1))
  have hm0 : 0 < m := lt_min (by positivity) (by positivity)
  obtain ⟨p, hpd, hp1, hpi⟩ := hCp k hk b ν hν d hd0.le hdB Ω
    hΩ.isOpen.measurableSet fun y hy ↦ by
      refine ⟨?_, hsupp y hy⟩
      rw [dist_eq_norm]
      have := norm_sub_le y b
      have := hB _ (subset_closure hy)
      linarith
  rw [← hxb] at hp1
  have h1 := hKk.sq_le hV (mem_polySpace_iff.2 ⟨p, hpd, rfl⟩) x
  rw [integral_domainMeasure (fun y ↦ MvPolynomial.eval (fun i ↦ y i) p ^ 2) |>.symm
    |> fun h ↦ show ∫ y, polyFun univ p y ^ 2 ∂domainMeasure Ω =
      ∫ y in Ω, MvPolynomial.eval (fun i ↦ y i) p ^ 2 from h.symm, polyFun_apply, hp1,
    one_pow] at h1
  have h2 : m * (√d / (k : ℝ) ^ n + 1 / (k : ℝ) ^ (n + 1)) ≤ 2 := by
    have h3 : m * (√d / (k : ℝ) ^ n) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq ?_
      have : √d ≠ 0 := (Real.sqrt_pos.2 hd0).ne'
      field_simp
    have h4 : m * (1 / (k : ℝ) ^ (n + 1)) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq ?_
      field_simp
    linarith
  have h5 : m ≤ 2 * Cp * v := by
    have h6 := h1.trans (mul_le_mul_of_nonneg_left hpi hv0)
    have h7 := mul_le_mul_of_nonneg_left h6 hm0.le
    have h8 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hv0 hCp0.le)
    nlinarith
  exact h5

/-- The upper bound in (1.5), from the estimate for a ball inside the domain. -/
private lemma exists_kernel_le_mul_min (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel univ (domainMeasure Ω) (fun _ ↦ 0) K) :
    ∃ U : ℝ, 0 < U ∧ ∀ k : ℕ, 1 ≤ k → ∀ x : (univ : Set (Rn n)), (x : Rn n) ∈ Ω →
      K k x x ≤ U * min ((k : ℝ) ^ n / √(infDist (x : Rn n) Ωᶜ)) ((k : ℝ) ^ (n + 1)) := by
  obtain ⟨r, hr0, hr⟩ := hΩ.exists_interior_ball
  obtain ⟨Cb, hCb0, hCb⟩ := exists_sq_eval_le_ball hn
  obtain ⟨B, hB0, hB⟩ := hΩ.isBounded.closure.exists_pos_norm_le
  set c0 : ℝ := min 1 (r / (2 * B)) / r with hc0
  have hc00 : 0 < c0 := div_pos (lt_min one_pos (by positivity)) hr0
  set U : ℝ := Cb * (r ^ n)⁻¹ * (1 + (√c0)⁻¹)
  have hU0 : 0 < U := by positivity
  refine ⟨U, hU0, fun k hk x hx ↦ ?_⟩
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have hKk := hK.isKernel_domainMeasure k
  set d := infDist (x : Rn n) Ωᶜ with hd
  have hd0 : 0 < d := hΩ.infDist_pos hn hx
  set v := K k x x with hv
  have hv0 : 0 ≤ v := hKk.diag_nonneg x
  have hdB : d ≤ 2 * B := by
    obtain ⟨b, ν, hν, hbcl, hxb, -⟩ := hΩ.exists_support hn hx
    rw [← hd] at hxb
    have h1 : dist b (x : Rn n) = d := by
      rw [dist_eq_norm, show b - (x : Rn n) = d • ν by rw [hxb]; abel, norm_smul, hν, mul_one,
        Real.norm_eq_abs, abs_of_pos hd0]
    have := dist_le_norm_add_norm b (x : Rn n)
    have := hB _ (subset_closure hx)
    have := hB _ hbcl
    linarith
  set m := min ((k : ℝ) ^ n / √d) ((k : ℝ) ^ (n + 1)) with hm
  have hm0 : 0 < m := lt_min (by positivity) (by positivity)
  obtain ⟨a, hball, hxa, hmin⟩ := hr x hx
  obtain ⟨p, hpd, hp⟩ := mem_polySpace_iff.1 (hKk.mem x)
  have hpx : MvPolynomial.eval (fun i ↦ (x : Rn n) i) p = v := by
    rw [hv, ← hp, polyFun_apply]
  have hint : ∫ y in ball a r, MvPolynomial.eval (fun i ↦ y i) p ^ 2 ≤ v := by
    have h1 : v = ∫ y in Ω, MvPolynomial.eval (fun i ↦ y i) p ^ 2 := by
      rw [hv, hKk.diag_eq x, ← integral_domainMeasure, ← hp]
      rfl
    rw [h1]
    refine setIntegral_mono_set ?_ (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hball)
    exact hΩ.integrableOn (((MvPolynomial.continuous_eval p).comp
        (PiLp.continuous_ofLp 2 _)).pow 2)
  obtain ⟨h1, h2⟩ := hCb k hk p hpd a r hr0 x hxa
  rw [hpx] at h1 h2
  set s := (r - dist (x : Rn n) a) / r with hs
  have hsd : c0 * d ≤ s := by
    rw [hs, hc0, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (le_trans ?_ hmin) hr0.le
    rcases le_total d r with h | h
    · rw [← hd, min_eq_right h]
      exact mul_le_of_le_one_left hd0.le (min_le_left _ _)
    · rw [← hd, min_eq_left h]
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hd0.le).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hdB hr0.le
  rcases hv0.eq_or_lt with hv' | hv'
  · rw [← hv']
    exact mul_nonneg hU0.le hm0.le
  have h3 : √s * v ≤ Cb * (k : ℝ) ^ n * (r ^ n)⁻¹ := by
    refine le_of_mul_le_mul_right ?_ hv'
    calc √s * v * v = √s * v ^ 2 := by ring
      _ ≤ _ := h1.trans (mul_le_mul_of_nonneg_left hint (by positivity))
  have h4 : v ≤ Cb * (k : ℝ) ^ (n + 1) * (r ^ n)⁻¹ := by
    refine le_of_mul_le_mul_right ?_ hv'
    calc v * v = v ^ 2 := by ring
      _ ≤ _ := h2.trans (mul_le_mul_of_nonneg_left hint (by positivity))
  rw [hm, mul_min_of_nonneg _ _ hU0.le]
  have hc : 0 ≤ (√c0)⁻¹ := by positivity
  refine le_min ?_ ?_
  · have h5 : √c0 * √d * v ≤ Cb * (k : ℝ) ^ n * (r ^ n)⁻¹ := by
      rw [← Real.sqrt_mul hc00.le]
      exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsd) hv0).trans h3
    have h6 : v ≤ Cb * (r ^ n)⁻¹ * (√c0)⁻¹ * ((k : ℝ) ^ n / √d) := by
      have h7 : 0 < √c0 * √d := mul_pos (Real.sqrt_pos.2 hc00) (Real.sqrt_pos.2 hd0)
      rw [← le_div_iff₀' h7] at h5
      refine h5.trans_eq ?_
      field_simp
    refine h6.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  · refine h4.trans ?_
    have h5 : Cb * (r ^ n)⁻¹ ≤ U :=
      le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hc)
    refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h5 (by positivity))

/-- **Theorem 4**, the estimates (1.5): `K_k(x, x)` is comparable to `min (kⁿ / √d(x)) k^{n+1}`.
-/
theorem IsSmoothConvexDomain.exists_kernel_bounds (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel univ (domainMeasure Ω) (fun _ ↦ 0) K) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x : (univ : Set (Rn n)), (x : Rn n) ∈ Ω →
      C⁻¹ * min ((k : ℝ) ^ n / √(infDist (x : Rn n) Ωᶜ)) ((k : ℝ) ^ (n + 1)) ≤ K k x x ∧
        K k x x ≤ C * min ((k : ℝ) ^ n / √(infDist (x : Rn n) Ωᶜ)) ((k : ℝ) ^ (n + 1)) := by
  obtain ⟨U, hU0, hU⟩ := exists_kernel_le_mul_min hn hΩ hK
  obtain ⟨L, -, hL⟩ := exists_min_le_mul_kernel hn hΩ hK
  refine ⟨max U L, lt_max_of_lt_left hU0, fun k hk x hx ↦ ?_⟩
  have hm0 : 0 ≤ min ((k : ℝ) ^ n / √(infDist (x : Rn n) Ωᶜ)) ((k : ℝ) ^ (n + 1)) :=
    le_min (by positivity) (by positivity)
  constructor
  · rw [inv_mul_le_iff₀ (lt_max_of_lt_left hU0)]
    exact (hL k hk x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ((hK.isKernel_domainMeasure k).diag_nonneg x))
  · exact (hU k hk x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hm0)

/-! ## Consequences -/

/-- The kernels of a smoothly bounded convex domain have the Bernstein–Markov property. -/
theorem IsSmoothConvexDomain.bernsteinMarkov (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel univ (domainMeasure Ω) (fun _ ↦ 0) K) :
    BernsteinMarkov (domainMeasure Ω) (fun _ ↦ 0) K := by
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := hΩ.exists_kernel_bounds hn hK
  obtain ⟨c, -, hc⟩ := hΩ.exists_kernel_zero hK
  set B := max C c
  have hB0 : 0 ≤ B := le_trans hC0.le (le_max_left _ _)
  set m : ℝ := min 1 (ε / (n + 1))
  have hm0 : 0 < m := lt_min one_pos (by positivity)
  refine ⟨B / m ^ (n + 1), fun k x hx ↦ ?_⟩
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one]
  have hΩk : ∀ y ∈ Ω, K k ⟨y, mem_univ y⟩ ⟨y, mem_univ y⟩ ≤ B * ((k : ℝ) + 1) ^ (n + 1) := by
    intro y hy
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [hc, Nat.cast_zero, zero_add, one_pow, mul_one]
      exact le_max_right _ _
    refine (hC k hk ⟨y, mem_univ y⟩ hy).2.trans ?_
    refine mul_le_mul (le_max_left _ _) ((min_le_right _ _).trans ?_)
      (le_min (by positivity) (by positivity)) hB0
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
  have hcl : K k x x ≤ B * ((k : ℝ) + 1) ^ (n + 1) :=
    le_of_mem_support_domainMeasure (hΩ.continuous_diag hK k) continuous_const hΩk hx
  refine hcl.trans ?_
  have h1 : (m * ((k : ℝ) + 1)) ^ (n + 1) ≤ Real.exp (ε * k) := by
    have h2 : m * ((k : ℝ) + 1) ≤ Real.exp (ε * k / (n + 1)) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      have h3 : m * (k : ℝ) ≤ ε / (n + 1) * k :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
      have h4 : m ≤ 1 := min_le_left _ _
      rw [mul_add, mul_one, mul_div_right_comm]
      linarith
    refine (pow_le_pow_left₀ (by positivity) h2 _).trans_eq ?_
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    field_simp
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hm0 _), mul_assoc, ← mul_pow, mul_comm _ m]
  exact mul_le_mul_of_nonneg_left h1 hB0

/-- The kernels of a smoothly bounded convex domain have moderate growth. -/
theorem IsSmoothConvexDomain.moderateGrowth (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel univ (domainMeasure Ω) (fun _ ↦ 0) K) :
    ModerateGrowth (domainMeasure Ω) K := by
  obtain ⟨C, hC0, hC⟩ := hΩ.exists_kernel_bounds hn hK
  obtain ⟨c, hc0, hc⟩ := hΩ.exists_kernel_zero hK
  set D := max (C * C * 2 ^ (n + 1)) (C / c)
  refine ⟨D, fun k x hx ↦ ?_⟩
  have hΩk : ∀ y ∈ Ω, K (k + 1) ⟨y, mem_univ y⟩ ⟨y, mem_univ y⟩ ≤
      D * K k ⟨y, mem_univ y⟩ ⟨y, mem_univ y⟩ := by
    intro y hy
    set z : (univ : Set (Rn n)) := ⟨y, mem_univ y⟩
    have h1 := (hC (k + 1) (by omega) z hy).2
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h2 : K (0 + 1) z z ≤ C := by
        refine h1.trans (mul_le_of_le_one_right hC0.le ((min_le_right _ _).trans_eq ?_))
        simp
      refine h2.trans ?_
      rw [hc]
      calc C = C / c * c := (div_mul_cancel₀ C hc0.ne').symm
        _ ≤ D * c := mul_le_mul_of_nonneg_right (le_max_right _ _) hc0.le
    have h2 := (hC k hk z hy).1
    have hKk : 0 ≤ K k z z := (hK.isKernel_domainMeasure k).diag_nonneg z
    set d := infDist (z : Rn n) Ωᶜ
    have hk1 : (((k + 1 : ℕ) : ℝ)) ≤ 2 * k := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      push_cast
      linarith
    have h3 : min (((k + 1 : ℕ) : ℝ) ^ n / √d) (((k + 1 : ℕ) : ℝ) ^ (n + 1)) ≤
        2 ^ (n + 1) * min ((k : ℝ) ^ n / √d) ((k : ℝ) ^ (n + 1)) := by
      rw [mul_min_of_nonneg _ _ (by positivity)]
      refine min_le_min ?_ ?_
      · rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hk1 n).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_succ n))
          (by positivity)
      · rw [← mul_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hk1 _
    rw [inv_mul_le_iff₀ hC0] at h2
    calc K (k + 1) z z ≤ C * (2 ^ (n + 1) * (C * K k z z)) :=
          h1.trans (mul_le_mul_of_nonneg_left
            (h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) hC0.le)
      _ = C * C * 2 ^ (n + 1) * K k z z := by ring
      _ ≤ D * K k z z := mul_le_mul_of_nonneg_right (le_max_left _ _) hKk
  exact le_of_mem_support_domainMeasure (hΩ.continuous_diag hK (k + 1))
    (continuous_const.mul (hΩ.continuous_diag hK k)) hΩk hx

end RealSampling
