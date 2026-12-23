/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Hilbert.Transport
public import RealSampling.Hilbert.Kernel
public import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# Zeros of orthogonal polynomials

Section 3.4 of Berman and Ortega-Cerdà, *Sampling of real multivariate polynomials and
pluripotential theory*. Let `μ` be a finite measure on `ℝ` with compact infinite support and `q_k`
its orthogonal polynomials. The `k + 1` zeros of `q_{k+1}` are real, simple and lie in the convex
hull of the support; the kernel of the polynomials of degree `≤ k` vanishes at pairs of different
zeros, so that the zeros are simultaneously sampling and interpolating with constant one (the Gauss
quadrature identity); and the counting measures of the zeros have the same weak limits as the
measures `K_k(x, x) μ / (k + 1)`. The last statement follows from a transport plan whose second
moment is bounded. See `blueprint/M14_Orthogonal.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

/-- The polynomials of degree at most `k`, as functions on `ℝ`. -/
def polyLE (k : ℕ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ∃ p : Polynomial ℝ, p.natDegree ≤ k ∧ f = fun x ↦ p.eval x}
  add_mem' := by
    rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p + q, (Polynomial.natDegree_add_le p q).trans (max_le hp hq), by ext x; simp⟩
  zero_mem' := ⟨0, by simp, by ext x; simp⟩
  smul_mem' := by
    rintro c _ ⟨p, hp, rfl⟩
    exact ⟨c • p, (Polynomial.natDegree_smul_le c p).trans hp, by ext x; simp⟩

/-- `q` is a sequence of orthogonal polynomials for the measure `μ`. -/
structure IsOrthogonalSeq (μ : Measure ℝ) (q : ℕ → Polynomial ℝ) : Prop where
  natDegree_eq : ∀ k, (q k).natDegree = k
  ne_zero : ∀ k, q k ≠ 0
  integral_eq_zero : ∀ j k, j ≠ k → ∫ x, (q j).eval x * (q k).eval x ∂μ = 0

variable {μ : Measure ℝ}

private theorem poly_eq_zero_of_support {p : Polynomial ℝ} (hi : μ.support.Infinite) (a : ℝ)
    (h : ∀ x ∈ μ.support, x ≠ a → p.eval x = 0) : p = 0 := by
  have hsub : μ.support \ {a} ⊆ {x | p.IsRoot x} := fun x hx ↦ h x hx.1 hx.2
  exact Polynomial.eq_zero_of_infinite_isRoot p ((hi.sdiff (finite_singleton a)).mono hsub)

variable [IsFiniteMeasure μ] {q : ℕ → Polynomial ℝ}

section Helpers

private theorem integrable_of_continuous (hc : IsCompact μ.support) {f : ℝ → ℝ}
    (hf : Continuous f) : Integrable f μ :=
  integrable_of_continuous_of_compl hc Measure.measure_compl_support hf

private theorem memLp_two_of_continuous (hc : IsCompact μ.support) {f : ℝ → ℝ}
    (hf : Continuous f) : MemLp f 2 μ :=
  memLp_of_continuous_of_compl hc Measure.measure_compl_support hf 2

/-- A continuous nonnegative function with integral zero vanishes on the support. -/
private theorem eq_zero_on_support (hc : IsCompact μ.support) {g : ℝ → ℝ} (hg : Continuous g)
    (h0 : ∀ x ∈ μ.support, 0 ≤ g x) (hi : ∫ x, g x ∂μ = 0) : ∀ x ∈ μ.support, g x = 0 := by
  have hae : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.mem_of_superset Measure.support_mem_ae h0) (integrable_of_continuous hc hg)).1 hi
  exact Measure.support_subset_of_isClosed (isClosed_eq hg continuous_const) hae

private theorem integral_eval_sq_pos (hc : IsCompact μ.support) (hi : μ.support.Infinite)
    {p : Polynomial ℝ} (hp : p ≠ 0) : 0 < ∫ x, p.eval x ^ 2 ∂μ := by
  refine (integral_nonneg fun x ↦ sq_nonneg _).lt_of_ne fun h ↦ hp ?_
  refine poly_eq_zero_of_support hi 0 fun x hx _ ↦ ?_
  exact pow_eq_zero_iff two_ne_zero |>.1 <|
    eq_zero_on_support hc (p.continuous.fun_pow 2) (fun x _ ↦ sq_nonneg _) h.symm x hx

/-- `q n` is orthogonal to all the polynomials of degree `< n`. -/
private theorem integral_mul_eq_zero (hq : IsOrthogonalSeq μ q) (hc : IsCompact μ.support)
    {n : ℕ} {p : Polynomial ℝ} (hp : p.degree < (n : ℕ)) :
    ∫ x, p.eval x * (q n).eval x ∂μ = 0 := by
  induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    by_cases h0 : p = 0
    · simp [h0]
    have hdn : d < n := hd ▸ (Polynomial.natDegree_lt_iff_degree_lt h0).2 hp
    set c := p.leadingCoeff / (q d).leadingCoeff with hcdef
    have hlq : (q d).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 (hq.ne_zero d)
    have hc0 : c ≠ 0 := div_ne_zero (Polynomial.leadingCoeff_ne_zero.2 h0) hlq
    set r := p - Polynomial.C c * q d with hr
    have hdeg : r.degree < p.degree := by
      refine Polynomial.degree_sub_lt_left ?_ h0 ?_
      · rw [Polynomial.degree_C_mul hc0, Polynomial.degree_eq_natDegree h0,
          Polynomial.degree_eq_natDegree (hq.ne_zero d), hq.natDegree_eq, hd]
      · rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hcdef,
          div_mul_cancel₀ _ hlq]
    have hr0 : ∫ x, r.eval x * (q n).eval x ∂μ = 0 := by
      by_cases hr0 : r = 0
      · simp [hr0]
      · exact ih r.natDegree (hd ▸ Polynomial.natDegree_lt_natDegree hr0 hdeg)
          (hdeg.trans hp) rfl
    have hpr : ∀ x, p.eval x * (q n).eval x =
        r.eval x * (q n).eval x + c * ((q d).eval x * (q n).eval x) := by
      intro x
      simp only [hr, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
      ring
    simp_rw [hpr]
    rw [integral_add (integrable_of_continuous hc (by fun_prop))
      (integrable_of_continuous hc (by fun_prop)), integral_const_mul, hr0,
      hq.integral_eq_zero d n hdn.ne]
    simp

private theorem integral_mul_succ_eq_zero (hq : IsOrthogonalSeq μ q) (hc : IsCompact μ.support)
    {k : ℕ} {p : Polynomial ℝ} (hp : p.natDegree ≤ k) :
    ∫ x, p.eval x * (q (k + 1)).eval x ∂μ = 0 :=
  integral_mul_eq_zero hq hc <|
    (Polynomial.degree_le_of_natDegree_le hp).trans_lt (by exact_mod_cast Nat.lt_succ_self k)

/-- The evaluation of polynomials, as a linear map into the functions. -/
private def evalLin : Polynomial ℝ →ₗ[ℝ] (ℝ → ℝ) where
  toFun p x := p.eval x
  map_add' p q := by ext; simp
  map_smul' c p := by ext; simp

private theorem polyLE_eq_map (k : ℕ) :
    polyLE k = (Polynomial.degreeLE ℝ k).map evalLin := by
  ext f
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, Polynomial.mem_degreeLE.2 (Polynomial.natDegree_le_iff_degree_le.1 hp), rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, Polynomial.natDegree_le_iff_degree_le.2 (Polynomial.mem_degreeLE.1 hp), rfl⟩

private theorem eval_mem_polyLE {k : ℕ} {p : Polynomial ℝ} (hp : p.natDegree ≤ k) :
    (fun x ↦ p.eval x) ∈ polyLE k := ⟨p, hp, rfl⟩

private theorem continuous_of_mem_polyLE {k : ℕ} {f : ℝ → ℝ} (hf : f ∈ polyLE k) :
    Continuous f := by
  obtain ⟨p, -, rfl⟩ := hf
  exact p.continuous

private theorem isL2Space_polyLE (hc : IsCompact μ.support) (hi : μ.support.Infinite) (k : ℕ) :
    IsL2Space (polyLE k) μ where
  finiteDimensional := by
    have : FiniteDimensional ℝ (Polynomial.degreeLE ℝ k) := by
      rw [← Polynomial.degreeLT_succ_eq_degreeLE]
      exact Module.Finite.equiv (Polynomial.degreeLTEquiv ℝ (k + 1)).symm
    rw [polyLE_eq_map]
    infer_instance
  memLp f hf := memLp_two_of_continuous hc (continuous_of_mem_polyLE hf)
  eq_zero := by
    rintro f ⟨p, -, rfl⟩ h
    have : p = 0 := by
      by_contra hp
      refine (integral_eval_sq_pos hc hi hp).ne' (integral_eq_zero_of_ae ?_)
      filter_upwards [h] with x hx
      simp_all
    ext x
    simp [this]

private theorem finrank_polyLE (k : ℕ) : Module.finrank ℝ (polyLE k) = k + 1 := by
  have hinj : Function.Injective evalLin := fun p r h ↦ Polynomial.funext fun x ↦ congrFun h x
  rw [polyLE_eq_map, ← (Submodule.equivMapOfInjective evalLin hinj _).finrank_eq,
    ← Polynomial.degreeLT_succ_eq_degreeLE, Polynomial.finrank_degreeLT]

/-- If `q_{k+1} = (x - y) r`, then `r` represents a multiple of the evaluation at `y`. -/
private theorem integral_quotient_mul (hq : IsOrthogonalSeq μ q) (hc : IsCompact μ.support)
    {k : ℕ} {y : ℝ} {r : Polynomial ℝ} (hr : q (k + 1) = (Polynomial.X - Polynomial.C y) * r)
    {p : Polynomial ℝ} (hp : p.natDegree ≤ k) :
    ∫ x, r.eval x * p.eval x ∂μ = p.eval y * ∫ x, r.eval x ∂μ := by
  obtain ⟨s, hs⟩ : (Polynomial.X - Polynomial.C y) ∣ (p - Polynomial.C (p.eval y)) :=
    Polynomial.X_sub_C_dvd_sub_C_eval
  have hsdeg : s.natDegree ≤ k := by
    by_cases hs0 : s = 0
    · simp [hs0]
    have := congrArg Polynomial.natDegree hs
    rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_mul
      (Polynomial.X_sub_C_ne_zero y) hs0, Polynomial.natDegree_X_sub_C] at this
    omega
  have h1 : ∀ x, r.eval x * p.eval x =
      s.eval x * (q (k + 1)).eval x + p.eval y * r.eval x := by
    intro x
    have h2 := congrArg (Polynomial.eval x) hs
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X] at h2
    rw [hr]
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X]
    linear_combination r.eval x * h2
  simp_rw [h1]
  rw [integral_add (integrable_of_continuous hc (by fun_prop))
    (integrable_of_continuous hc (by fun_prop)), integral_const_mul,
    integral_mul_succ_eq_zero hq hc hsdeg, zero_add]

/-- The kernel at a zero `y` of `q_{k+1}` is a multiple of `q_{k+1}(x) / (x - y)`. -/
private theorem kernel_at_root (hq : IsOrthogonalSeq μ q) (hc : IsCompact μ.support)
    (hi : μ.support.Infinite) {k : ℕ} {K : ℝ → ℝ → ℝ} (hK : IsKernel (polyLE k) μ K) {y : ℝ}
    (hy : y ∈ (q (k + 1)).roots.toFinset) :
    ∃ r : Polynomial ℝ, q (k + 1) = (Polynomial.X - Polynomial.C y) * r ∧ r.natDegree = k ∧
      (∫ x, r.eval x ∂μ) ≠ 0 ∧
      (∀ p : Polynomial ℝ, p.natDegree ≤ k →
        ∫ x, r.eval x * p.eval x ∂μ = p.eval y * ∫ x, r.eval x ∂μ) ∧
      (∀ x, K y x = r.eval x / ∫ z, r.eval z ∂μ) ∧ 0 < K y y := by
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (hq.ne_zero _)] at hy
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.2 hy
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hq.ne_zero (k + 1) (by simpa using hr)
  have hrdeg : r.natDegree = k := by
    have := congrArg Polynomial.natDegree hr
    rw [hq.natDegree_eq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero y) hr0,
      Polynomial.natDegree_X_sub_C] at this
    omega
  have hrep : ∀ p : Polynomial ℝ, p.natDegree ≤ k →
      ∫ x, r.eval x * p.eval x ∂μ = p.eval y * ∫ x, r.eval x ∂μ :=
    fun p hp ↦ integral_quotient_mul hq hc hr hp
  have hsq : ∫ x, r.eval x ^ 2 ∂μ = r.eval y * ∫ x, r.eval x ∂μ := by
    simpa only [sq] using hrep r hrdeg.le
  have hpos := integral_eval_sq_pos hc hi hr0
  have hI : (∫ x, r.eval x ∂μ) ≠ 0 := by
    intro h
    rw [hsq, h, mul_zero] at hpos
    exact lt_irrefl _ hpos
  have hKy : ∀ x, K y x = r.eval x / ∫ z, r.eval z ∂μ := by
    obtain ⟨p, hp, hKp⟩ := hK.mem y
    set I := ∫ z, r.eval z ∂μ
    set g := p - Polynomial.C I⁻¹ * r with hg
    have hgdeg : g.natDegree ≤ k :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le hp ((Polynomial.natDegree_C_mul_le _ _).trans hrdeg.le))
    have h1 : ∫ x, p.eval x * g.eval x ∂μ = g.eval y := by
      have h := hK.reproducing _ (eval_mem_polyLE hgdeg) y
      rwa [hKp] at h
    have h2 : ∫ x, r.eval x * g.eval x ∂μ = g.eval y * I := hrep g hgdeg
    have h3 : ∫ x, g.eval x ^ 2 ∂μ = 0 := by
      have h4 : ∀ x, g.eval x ^ 2 = p.eval x * g.eval x - I⁻¹ * (r.eval x * g.eval x) := by
        intro x
        have : g.eval x = p.eval x - I⁻¹ * r.eval x := by simp [hg]
        rw [sq]
        nth_rewrite 1 [this]
        ring
      simp_rw [h4]
      rw [integral_sub (integrable_of_continuous hc (by fun_prop))
        (integrable_of_continuous hc (by fun_prop)), integral_const_mul, h1, h2]
      field_simp
      ring
    have hg0 : g = 0 := by
      by_contra h
      exact (integral_eval_sq_pos hc hi h).ne' h3
    intro x
    rw [hKp]
    change p.eval x = _
    rw [sub_eq_zero.1 hg0]
    simp [div_eq_inv_mul]
  refine ⟨r, hr, hrdeg, hI, hrep, hKy, ?_⟩
  have hry : r.eval y = (∫ x, r.eval x ^ 2 ∂μ) / ∫ x, r.eval x ∂μ := by
    rw [hsq, mul_div_cancel_right₀ _ hI]
  rw [hKy, hry, div_div, ← sq]
  exact div_pos hpos (by positivity)

/-- The polynomial `q_{k+1}` has `k + 1` real zeros, counted with multiplicity. -/
private theorem card_roots_succ (hq : IsOrthogonalSeq μ q) (hc : IsCompact μ.support)
    (hi : μ.support.Infinite) (k : ℕ) : (q (k + 1)).roots.card = k + 1 := by
  set p := q (k + 1)
  have hp0 : p ≠ 0 := hq.ne_zero _
  have hpdeg : p.natDegree = k + 1 := hq.natDegree_eq _
  have horth : ∀ s : Polynomial ℝ, s.natDegree ≤ k → ∫ x, s.eval x * p.eval x ∂μ = 0 :=
    fun s hs ↦ integral_mul_succ_eq_zero hq hc hs
  obtain ⟨g, hg, hdeg, hroots⟩ := Polynomial.exists_prod_multiset_X_sub_C_mul p
  set s := (p.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod
  have hsm : s.Monic := Polynomial.monic_multiset_prod_of_monic _ _
    fun a _ ↦ Polynomial.monic_X_sub_C a
  have hsdeg : s.natDegree = p.roots.card :=
    Polynomial.natDegree_multiset_prod_X_sub_C_eq_card _
  by_contra hne
  have hsk : s.natDegree ≤ k := by omega
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hp0 (by simpa using hg.symm)
  have hgne : ∀ x, g.eval x ≠ 0 := fun x hx ↦ by
    have : x ∈ g.roots := (Polynomial.mem_roots hg0).2 hx
    simp [hroots] at this
  have hsign : ∀ x, 0 < g.eval x * g.eval 0 := by
    intro x
    by_contra h
    have h0 : (0 : ℝ) ∈ uIcc (g.eval x) (g.eval 0) := by
      rw [mem_uIcc]
      rcases (hgne 0).lt_or_gt with h0 | h0
      · exact Or.inr ⟨h0.le, not_lt.1 fun hx ↦ h (mul_pos_of_neg_of_neg hx h0)⟩
      · exact Or.inl ⟨not_lt.1 fun hx ↦ h (mul_pos hx h0), h0.le⟩
    obtain ⟨z, -, hz⟩ := intermediate_value_uIcc g.continuous.continuousOn h0
    exact hgne z hz
  have h1 : ∫ x, g.eval 0 * (s.eval x * p.eval x) ∂μ = 0 := by
    rw [integral_const_mul, horth s hsk, mul_zero]
  have h2 : ∀ x, g.eval 0 * (s.eval x * p.eval x) =
      s.eval x ^ 2 * (g.eval x * g.eval 0) := by
    intro x
    rw [← hg, Polynomial.eval_mul]
    ring
  simp_rw [h2] at h1
  refine hsm.ne_zero (poly_eq_zero_of_support hi 0 fun x hx _ ↦ ?_)
  have := eq_zero_on_support hc (by fun_prop)
    (fun x _ ↦ mul_nonneg (sq_nonneg _) (hsign x).le) h1 x hx
  exact pow_eq_zero_iff two_ne_zero |>.1 <|
    (mul_eq_zero.1 this).resolve_right (hsign x).ne'

/-- The zeros of `q_{k+1}` are simple. -/
private theorem nodup_roots_succ (hq : IsOrthogonalSeq μ q) (hc : IsCompact μ.support)
    (hi : μ.support.Infinite) (k : ℕ) : (q (k + 1)).roots.Nodup := by
  set p := q (k + 1)
  have hp0 : p ≠ 0 := hq.ne_zero _
  have hpdeg : p.natDegree = k + 1 := hq.natDegree_eq _
  have horth : ∀ s : Polynomial ℝ, s.natDegree ≤ k → ∫ x, s.eval x * p.eval x ∂μ = 0 :=
    fun s hs ↦ integral_mul_succ_eq_zero hq hc hs
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  rw [Polynomial.count_roots]
  by_contra h
  obtain ⟨r, hr⟩ := (Polynomial.le_rootMultiplicity_iff hp0).1 (by omega :
    2 ≤ p.rootMultiplicity a)
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hp0 (by simpa using hr)
  have hrdeg : r.natDegree ≤ k := by
    have := congrArg Polynomial.natDegree hr
    rw [hpdeg, Polynomial.natDegree_mul (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero a)) hr0,
      Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] at this
    omega
  have h2 : ∀ x, r.eval x * p.eval x = ((Polynomial.X - Polynomial.C a) * r).eval x ^ 2 := by
    intro x
    rw [hr]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow]
    ring
  have h1 := horth r hrdeg
  simp_rw [h2] at h1
  refine (integral_eval_sq_pos hc hi ?_).ne' h1
  exact mul_ne_zero (Polynomial.X_sub_C_ne_zero a) hr0

/-- The zeros of `q_{k+1}` are contained in the convex hull of the support. -/
private theorem mem_convexHull_of_isRoot (hq : IsOrthogonalSeq μ q) (hc : IsCompact μ.support)
    (hi : μ.support.Infinite) {k : ℕ} {c : ℝ} (hcr : (q (k + 1)).IsRoot c) :
    c ∈ convexHull ℝ μ.support := by
  set p := q (k + 1)
  have hp0 : p ≠ 0 := hq.ne_zero _
  have hpdeg : p.natDegree = k + 1 := hq.natDegree_eq _
  have horth : ∀ s : Polynomial ℝ, s.natDegree ≤ k → ∫ x, s.eval x * p.eval x ∂μ = 0 :=
    fun s hs ↦ integral_mul_succ_eq_zero hq hc hs
  by_contra hout
  have hside : (∀ x ∈ μ.support, c ≤ x) ∨ ∀ x ∈ μ.support, x ≤ c := by
    by_contra h
    simp only [not_or, not_forall, not_le, exists_prop] at h
    obtain ⟨⟨a, ha, hac⟩, b, hb, hcb⟩ := h
    exact hout <| (convex_convexHull ℝ μ.support).ordConnected.out
      (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb) ⟨hac.le, hcb.le⟩
  obtain ⟨σ, hσ0, hσ⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ x ∈ μ.support, 0 ≤ σ * (x - c) := by
    rcases hside with h | h
    · exact ⟨1, one_ne_zero, fun x hx ↦ by linarith [h x hx]⟩
    · exact ⟨-1, by norm_num, fun x hx ↦ by linarith [h x hx]⟩
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.2 hcr
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hp0 (by simpa using hr)
  have hrdeg : r.natDegree ≤ k := by
    have := congrArg Polynomial.natDegree hr
    rw [hpdeg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hr0,
      Polynomial.natDegree_X_sub_C] at this
    omega
  have h1 : ∫ x, σ * (r.eval x * p.eval x) ∂μ = 0 := by
    rw [integral_const_mul, horth r hrdeg, mul_zero]
  have h2 : ∀ x, σ * (r.eval x * p.eval x) = r.eval x ^ 2 * (σ * (x - c)) := by
    intro x
    rw [hr]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    ring
  simp_rw [h2] at h1
  refine hr0 (poly_eq_zero_of_support hi c fun x hx hxc ↦ ?_)
  have := eq_zero_on_support hc (by fun_prop)
    (fun x hx ↦ mul_nonneg (sq_nonneg _) (hσ x hx)) h1 x hx
  exact pow_eq_zero_iff two_ne_zero |>.1 <|
    (mul_eq_zero.1 this).resolve_right (mul_ne_zero hσ0 (sub_ne_zero.2 hxc))

end Helpers

/-- The `k + 1` zeros of `q_{k+1}` are real and distinct, and they are contained in the convex
hull of the support of `μ`. -/
theorem IsOrthogonalSeq.card_roots (hq : IsOrthogonalSeq μ q) (hc : IsCompact μ.support)
    (hi : μ.support.Infinite) (k : ℕ) :
    (q (k + 1)).roots.toFinset.card = k + 1 ∧
      ∀ x ∈ (q (k + 1)).roots.toFinset, x ∈ convexHull ℝ μ.support := by
  refine ⟨by rw [Multiset.toFinset_card_of_nodup (nodup_roots_succ hq hc hi k),
    card_roots_succ hq hc hi k], fun c hcr ↦ ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (hq.ne_zero _)] at hcr
  exact mem_convexHull_of_isRoot hq hc hi hcr

/-- The kernel vanishes at the pairs of different zeros. -/
theorem IsOrthogonalSeq.kernel_eq_zero (hq : IsOrthogonalSeq μ q) (hc : IsCompact μ.support)
    (hi : μ.support.Infinite) {k : ℕ} {K : ℝ → ℝ → ℝ} (hK : IsKernel (polyLE k) μ K) {x y : ℝ}
    (hx : x ∈ (q (k + 1)).roots.toFinset) (hy : y ∈ (q (k + 1)).roots.toFinset) (hxy : x ≠ y) :
    K x y = 0 := by
  obtain ⟨r, hr, -, -, -, hKy, -⟩ := kernel_at_root hq hc hi hK hy
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (hq.ne_zero _), Polynomial.IsRoot.def, hr,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hx
  rw [hK.symm (isL2Space_polyLE hc hi k), hKy,
    (mul_eq_zero.1 hx).resolve_left (sub_ne_zero.2 hxy), zero_div]

/-- The sampling equality at the zeros of `q_{k+1}`. -/
theorem IsOrthogonalSeq.integral_sq_eq (hq : IsOrthogonalSeq μ q) (hc : IsCompact μ.support)
    (hi : μ.support.Infinite) {k : ℕ} {K : ℝ → ℝ → ℝ} (hK : IsKernel (polyLE k) μ K)
    {f : ℝ → ℝ} (hf : f ∈ polyLE k) :
    ∫ x, f x ^ 2 ∂μ = ∑ x ∈ (q (k + 1)).roots.toFinset, f x ^ 2 / K x x := by
  set Z := (q (k + 1)).roots.toFinset
  have hpos : ∀ x ∈ Z, 0 < K x x := fun x hx ↦ by
    obtain ⟨_, -, -, -, -, -, h⟩ := kernel_at_root hq hc hi hK hx
    exact h
  obtain ⟨p, hp, rfl⟩ := hf
  -- interpolation at the zeros
  have hex : ∀ x, ∃ s : Polynomial ℝ, s.natDegree ≤ k ∧ K x = fun y ↦ s.eval y := hK.mem
  choose s hsdeg hs using hex
  set g := p - ∑ x ∈ Z, Polynomial.C (p.eval x / K x x) * s x with hg
  have hgdeg : g.natDegree ≤ k :=
    (Polynomial.natDegree_sub_le _ _).trans <| max_le hp <|
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun x _ ↦
        (Polynomial.natDegree_C_mul_le _ _).trans (hsdeg x)
  have hgeval : ∀ y, g.eval y = p.eval y - ∑ x ∈ Z, p.eval x / K x x * K x y := by
    intro y
    simp only [hg, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, hs]
  have hg0 : g = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' g Z (fun y hy ↦ ?_)
      (by rw [(hq.card_roots hc hi k).1]; omega)
    rw [hgeval, Finset.sum_eq_single y]
    · rw [div_mul_cancel₀ _ (hpos y hy).ne', sub_self]
    · intro x hx hxy
      rw [hq.kernel_eq_zero hc hi hK hx hy hxy, mul_zero]
    · exact fun h ↦ absurd hy h
  have hexp : ∀ y, p.eval y = ∑ x ∈ Z, p.eval x / K x x * K x y := fun y ↦ by
    have := hgeval y
    rw [hg0, Polynomial.eval_zero] at this
    linarith
  have hint : ∀ x, Integrable (fun y ↦ p.eval x / K x x * (K x y * p.eval y)) μ := fun x ↦
    (integrable_of_continuous hc
      ((continuous_of_mem_polyLE (hK.mem x)).mul p.continuous)).const_mul _
  have h1 : ∀ y, p.eval y ^ 2 = ∑ x ∈ Z, p.eval x / K x x * (K x y * p.eval y) := by
    intro y
    rw [sq]
    nth_rewrite 1 [hexp y]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [show (∫ y, (fun x ↦ p.eval x) y ^ 2 ∂μ) =
      ∫ y, ∑ x ∈ Z, p.eval x / K x x * (K x y * p.eval y) ∂μ
    from integral_congr_ae (ae_of_all _ h1)]
  rw [integral_finsetSum _ fun x _ ↦ hint x]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_const_mul, hK.reproducing _ (eval_mem_polyLE hp) x]
  ring

/-- The monic orthogonal polynomials minimize the norm, hence their norms grow at most by the
bound of the support. -/
private theorem integral_sq_succ_le (hq : IsOrthogonalSeq μ q) (hc : IsCompact μ.support)
    {R : ℝ} (hR : ∀ x ∈ μ.support, |x| ≤ R) (k : ℕ) :
    ∫ x, (q (k + 1)).eval x ^ 2 ∂μ ≤
      ((q (k + 1)).leadingCoeff / (q k).leadingCoeff) ^ 2 * R ^ 2 * ∫ x, (q k).eval x ^ 2 ∂μ := by
  set l : ℕ → ℝ := fun n ↦ (q n).leadingCoeff
  set h : ℕ → ℝ := fun n ↦ ∫ x, (q n).eval x ^ 2 ∂μ
  have hl0 : ∀ n, l n ≠ 0 := fun n ↦ Polynomial.leadingCoeff_ne_zero.2 (hq.ne_zero n)
  set γ : ℝ := l (k + 1) / l k
  have hγ0 : γ ≠ 0 := div_ne_zero (hl0 _) (hl0 _)
  change h (k + 1) ≤ γ ^ 2 * R ^ 2 * h k
  set s := Polynomial.C γ * (Polynomial.X * q k) - q (k + 1) with hs
  have hXq : (Polynomial.X * q k).natDegree = k + 1 := by
    rw [Polynomial.natDegree_X_mul (hq.ne_zero k), hq.natDegree_eq]
  have hsdeg : s.natDegree ≤ k := by
    by_cases hs0 : s = 0
    · simp [hs0]
    have hlt : s.degree < (q (k + 1)).degree := by
      have hd : (Polynomial.C γ * (Polynomial.X * q k)).degree = (q (k + 1)).degree := by
        rw [Polynomial.degree_C_mul hγ0, Polynomial.degree_eq_natDegree
          (mul_ne_zero Polynomial.X_ne_zero (hq.ne_zero k)),
          Polynomial.degree_eq_natDegree (hq.ne_zero _), hXq, hq.natDegree_eq]
      refine hd ▸ Polynomial.degree_sub_lt_left hd
        (mul_ne_zero (Polynomial.C_ne_zero.2 hγ0)
          (mul_ne_zero Polynomial.X_ne_zero (hq.ne_zero k))) ?_
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul]
      exact div_mul_cancel₀ _ (hl0 k)
    have := Polynomial.natDegree_lt_natDegree hs0 hlt
    rw [hq.natDegree_eq] at this
    omega
  have h1 : ∀ x, (γ * (x * (q k).eval x)) ^ 2 =
      (q (k + 1)).eval x ^ 2 + 2 * (s.eval x * (q (k + 1)).eval x) + s.eval x ^ 2 := by
    intro x
    simp only [hs, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    ring
  have h2 : ∫ x, (γ * (x * (q k).eval x)) ^ 2 ∂μ = h (k + 1) + ∫ x, s.eval x ^ 2 ∂μ := by
    simp_rw [h1]
    rw [integral_add (integrable_of_continuous hc (by fun_prop))
      (integrable_of_continuous hc (by fun_prop)),
      integral_add (integrable_of_continuous hc (by fun_prop))
      (integrable_of_continuous hc (by fun_prop)), integral_const_mul,
      integral_mul_succ_eq_zero hq hc hsdeg, mul_zero, add_zero]
  have h3 : ∫ x, (γ * (x * (q k).eval x)) ^ 2 ∂μ ≤ γ ^ 2 * R ^ 2 * h k := by
    rw [← integral_const_mul]
    refine integral_mono_ae (integrable_of_continuous hc (by fun_prop))
      (integrable_of_continuous hc (by fun_prop))
      (Filter.Eventually.mono Measure.support_mem_ae fun x hx ↦ ?_)
    have hx2 : x ^ 2 ≤ R ^ 2 := sq_le_sq' (abs_le.1 (hR x hx)).1 (abs_le.1 (hR x hx)).2
    calc (γ * (x * (q k).eval x)) ^ 2 = x ^ 2 * (γ ^ 2 * (q k).eval x ^ 2) := by ring
      _ ≤ R ^ 2 * (γ ^ 2 * (q k).eval x ^ 2) := by gcongr
      _ = γ ^ 2 * R ^ 2 * (q k).eval x ^ 2 := by ring
  have h4 : 0 ≤ ∫ x, s.eval x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  linarith

/-- The integral identity at the zeros: the second moment of the transport plan. -/
private theorem sum_second_moment_le (hq : IsOrthogonalSeq μ q) (hc : IsCompact μ.support)
    (hi : μ.support.Infinite) {k : ℕ} {K : ℝ → ℝ → ℝ} (hK : IsKernel (polyLE k) μ K) {R : ℝ}
    (hR : ∀ x ∈ μ.support, |x| ≤ R) :
    ∑ a ∈ (q (k + 1)).roots.toFinset,
      ∫ x, (x - a) ^ 2 * (K a x / √(K a a)) ^ 2 ∂μ ≤ R ^ 2 := by
  set l : ℕ → ℝ := fun n ↦ (q n).leadingCoeff with hl
  set h : ℕ → ℝ := fun n ↦ ∫ x, (q n).eval x ^ 2 ∂μ
  have hl0 : ∀ n, l n ≠ 0 := fun n ↦ Polynomial.leadingCoeff_ne_zero.2 (hq.ne_zero n)
  have hhpos : ∀ n, 0 < h n := fun n ↦ integral_eval_sq_pos hc hi (hq.ne_zero n)
  set γ : ℝ := l (k + 1) / l k
  have hγ0 : γ ≠ 0 := div_ne_zero (hl0 _) (hl0 _)
  have hqk : (q k).natDegree ≤ k := (hq.natDegree_eq k).le
  -- each term
  have hterm : ∀ a ∈ (q (k + 1)).roots.toFinset,
      ∫ x, (x - a) ^ 2 * (K a x / √(K a a)) ^ 2 ∂μ =
        h (k + 1) / (γ ^ 2 * h k ^ 2) * ((q k).eval a ^ 2 / K a a) := by
    intro a ha
    obtain ⟨r, hr, hrdeg, hI, hrep, hKa, hKpos⟩ := kernel_at_root hq hc hi hK ha
    set I := ∫ z, r.eval z ∂μ with hIdef
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact hI (by simp [hIdef])
    have hlr : r.leadingCoeff = l (k + 1) := by
      simp only [hl]
      rw [hr, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_sub_C, one_mul]
    -- `r - γ q_k` has degree `< k`
    have hlow : (r - Polynomial.C γ * q k).degree < (k : ℕ) := by
      have hdr : r.degree = (k : ℕ) := by rw [Polynomial.degree_eq_natDegree hr0, hrdeg]
      refine hdr ▸ Polynomial.degree_sub_lt_left ?_ hr0 ?_
      · rw [hdr, Polynomial.degree_C_mul hγ0, Polynomial.degree_eq_natDegree (hq.ne_zero k),
          hq.natDegree_eq]
      · rw [hlr, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
        exact (div_mul_cancel₀ _ (hl0 k)).symm
    have h1 : ∫ x, r.eval x * (q k).eval x ∂μ = γ * h k := by
      have h2 : ∀ x, r.eval x * (q k).eval x =
          (r - Polynomial.C γ * q k).eval x * (q k).eval x + γ * (q k).eval x ^ 2 := by
        intro x
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
        ring
      simp_rw [h2]
      rw [integral_add (integrable_of_continuous hc (by fun_prop))
        (integrable_of_continuous hc (by fun_prop)), integral_const_mul,
        integral_mul_eq_zero hq hc hlow, zero_add]
    have h3 : γ * h k = (q k).eval a * I := h1 ▸ hrep _ hqk
    have hqa : (q k).eval a ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at h3
      exact (mul_ne_zero hγ0 (hhpos k).ne') h3
    have h4 : ∀ x, (x - a) ^ 2 * (K a x / √(K a a)) ^ 2 =
        (I ^ 2 * K a a)⁻¹ * (q (k + 1)).eval x ^ 2 := by
      intro x
      rw [div_pow, Real.sq_sqrt hKpos.le, hKa x, hr, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      ring
    simp_rw [h4]
    rw [integral_const_mul]
    have hIv : I = γ * h k / (q k).eval a := by
      rw [h3, mul_div_cancel_left₀ _ hqa]
    change (I ^ 2 * K a a)⁻¹ * h (k + 1) = _
    rw [hIv]
    have := (hhpos k).ne'
    have := hKpos.ne'
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ← hq.integral_sq_eq hc hi hK (eval_mem_polyLE hqk)]
  change h (k + 1) / (γ ^ 2 * h k ^ 2) * h k ≤ R ^ 2
  have hmin := integral_sq_succ_le hq hc hR k
  change h (k + 1) ≤ γ ^ 2 * R ^ 2 * h k at hmin
  have hk := hhpos k
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc h (k + 1) * h k ≤ γ ^ 2 * R ^ 2 * h k * h k := by gcongr
    _ = R ^ 2 * (γ ^ 2 * h k ^ 2) := by ring

/-- The difference between the normalized counting measure of the zeros of `q_{k+1}` and the
measure `K_k(x, x) μ / (k + 1)`, evaluated at `f`. -/
private def discrepancy (μ : Measure ℝ) (q : ℕ → Polynomial ℝ) (K : ℕ → ℝ → ℝ → ℝ)
    (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  (k + 1 : ℝ)⁻¹ * ∑ x ∈ (q (k + 1)).roots.toFinset, f x -
    (k + 1 : ℝ)⁻¹ * ∫ x, f x * K k x x ∂μ

/-- The transport estimate at the zeros, for a Lipschitz function. -/
private theorem norm_discrepancy_le (hq : IsOrthogonalSeq μ q) (hc : IsCompact μ.support)
    (hi : μ.support.Infinite) {K : ℕ → ℝ → ℝ → ℝ} (hK : ∀ k, IsKernel (polyLE k) μ (K k))
    {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ x ∈ μ.support, |x| ≤ R) {g : ℝ → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) (k : ℕ) :
    ‖discrepancy μ q K g k‖ ≤ L * R * √((k + 1 : ℝ)⁻¹) := by
  have hV := fun k ↦ isL2Space_polyLE (μ := μ) hc hi k
  have hKc : ∀ k x, Continuous (K k x) := fun k x ↦ continuous_of_mem_polyLE ((hK k).mem x)
  set Z := (q (k + 1)).roots.toFinset
  set v : ℝ → ℝ → ℝ := fun a x ↦ K k a x / √(K k a a) with hv
  have hpos : ∀ a ∈ Z, 0 < K k a a := fun a ha ↦ by
    obtain ⟨_, -, -, -, -, -, h⟩ := kernel_at_root hq hc hi (hK k) ha
    exact h
  have hvc : ∀ a, Continuous (v a) := fun a ↦ (hKc k a).div_const _
  have hone : ∀ a ∈ Z, ∫ x, v a x * v a x ∂μ = 1 := by
    intro a ha
    have h1 : ∀ x, v a x * v a x = (K k a a)⁻¹ * (K k a x * K k a x) := by
      intro x
      simp only [hv]
      rw [div_mul_div_comm, Real.mul_self_sqrt (hpos a ha).le, div_eq_inv_mul]
    simp_rw [h1]
    rw [integral_const_mul, (hK k).reproducing _ ((hK k).mem a) a,
      inv_mul_cancel₀ (hpos a ha).ne']
  have hsum : ∀ x, ∑ a ∈ Z, v a x * v a x = K k x x := by
    intro x
    have h1 := hq.integral_sq_eq hc hi (hK k) ((hK k).mem x)
    rw [← (hK k).diag_eq x] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    simp only [hv]
    rw [div_mul_div_comm, Real.mul_self_sqrt (hpos a ha).le, (hK k).symm (hV k) a x, sq]
  have hdist : ∀ a x : ℝ, dist a x ^ 2 = (x - a) ^ 2 := fun a x ↦ by
    rw [Real.dist_eq, sq_abs]
    ring
  have hA : ∑ a ∈ Z, ∫ x, dist a x ^ 2 * v a x ^ 2 ∂μ ≤ R ^ 2 := by
    simp_rw [hdist]
    exact sum_second_moment_le hq hc hi (hK k) hR
  have hB : ∑ a ∈ Z, ∫ x, v a x ^ 2 ∂μ ≤ (k + 1 : ℝ) := by
    rw [Finset.sum_congr rfl fun a ha ↦ (by
      simp_rw [sq]
      exact hone a ha : ∫ x, v a x ^ 2 ∂μ = 1)]
    rw [Finset.sum_const, (hq.card_roots hc hi k).1]
    simp
  have hmain := abs_sum_sub_integral_le (ν := μ) Z (v := v) (g := v) hg
    (fun a _ ↦ memLp_two_of_continuous hc (hvc a))
    (fun a _ ↦ memLp_two_of_continuous hc (hvc a))
    (fun a _ ↦ memLp_two_of_continuous hc
      ((continuous_const.dist continuous_id).mul (hvc a))) hA hB
  rw [Finset.sum_congr rfl fun a ha ↦ (by rw [hone a ha, one_mul] :
    (∫ x, v a x * v a x ∂μ) * g a = g a)] at hmain
  simp_rw [hsum] at hmain
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hsqrt : √(R ^ 2 * (k + 1 : ℝ)) = R * √(k + 1 : ℝ) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR0]
  rw [hsqrt] at hmain
  simp only [discrepancy]
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hk)]
  refine (mul_le_mul_of_nonneg_left hmain (inv_pos.2 hk).le).trans_eq ?_
  have h1 : √((k + 1 : ℝ)⁻¹) = (k + 1 : ℝ)⁻¹ * √(k + 1 : ℝ) := by
    rw [Real.sqrt_inv, inv_mul_eq_div, Real.sqrt_div_self]
  rw [h1]
  ring

/-- The discrepancy is small for functions which are uniformly small on an interval that contains
the support. -/
private theorem norm_discrepancy_sub_le (hq : IsOrthogonalSeq μ q) (hc : IsCompact μ.support)
    (hi : μ.support.Infinite) {K : ℕ → ℝ → ℝ → ℝ} (hK : ∀ k, IsKernel (polyLE k) μ (K k))
    {R : ℝ} (hR : μ.support ⊆ Icc (-R) R) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {δ : ℝ} (hfg : ∀ x ∈ Icc (-R) R, ‖f x - g x‖ ≤ δ) (k : ℕ) :
    ‖discrepancy μ q K f k - discrepancy μ q K g k‖ ≤ 2 * δ := by
  have hV := isL2Space_polyLE (μ := μ) hc hi k
  have hZ : ∀ a ∈ (q (k + 1)).roots.toFinset, a ∈ Icc (-R) R := fun a ha ↦
    convexHull_min hR (convex_Icc _ _) ((hq.card_roots hc hi k).2 a ha)
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hsum : ‖∑ x ∈ (q (k + 1)).roots.toFinset, (f x - g x)‖ ≤ (k + 1) * δ := by
    refine (norm_sum_le_of_le _ fun a ha ↦ hfg a (hZ a ha)).trans_eq ?_
    rw [Finset.sum_const, (hq.card_roots hc hi k).1]
    simp
  have hint : ‖∫ x, (f x - g x) * K k x x ∂μ‖ ≤ (k + 1) * δ := by
    have h1 : ∫ x, δ * K k x x ∂μ = (k + 1) * δ := by
      rw [integral_const_mul, (hK k).integral_diag hV, finrank_polyLE]
      push_cast
      ring
    rw [← h1]
    refine norm_integral_le_of_norm_le (((hK k).integrable_diag hV).const_mul _)
      (Filter.Eventually.mono Measure.support_mem_ae fun x hx ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg ((hK k).diag_nonneg x)]
    exact mul_le_mul_of_nonneg_right (hfg x (hR hx)) ((hK k).diag_nonneg x)
  have hKf : ∀ u : ℝ → ℝ, Continuous u → Integrable (fun x ↦ u x * K k x x) μ := by
    intro u hu
    have hcont : Continuous fun x ↦ K k x x := by
      have := hV.finiteDimensional
      obtain ⟨e, he⟩ := hV.exists_isONB
      simp only [(hK k).eq_sum he]
      exact continuous_finsetSum _ fun i _ ↦
        (continuous_of_mem_polyLE (he.mem i)).mul (continuous_of_mem_polyLE (he.mem i))
    exact integrable_of_continuous hc (hu.mul hcont)
  have heq : discrepancy μ q K f k - discrepancy μ q K g k =
      (k + 1 : ℝ)⁻¹ * (∑ x ∈ (q (k + 1)).roots.toFinset, (f x - g x))
        - (k + 1 : ℝ)⁻¹ * ∫ x, (f x - g x) * K k x x ∂μ := by
    simp only [discrepancy, sub_mul]
    rw [Finset.sum_sub_distrib, integral_sub (hKf f hf) (hKf g hg)]
    ring
  rw [heq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (inv_pos.2 hk).le]
  refine (add_le_add (mul_le_mul_of_nonneg_left hsum (inv_pos.2 hk).le)
    (mul_le_mul_of_nonneg_left hint (inv_pos.2 hk).le)).trans_eq ?_
  rw [inv_mul_cancel_left₀ hk.ne']
  ring

/-- The normalized counting measures of the zeros and the measures `K_k(x, x) μ / (k + 1)` have
the same weak limits. -/
theorem IsOrthogonalSeq.tendsto_sub (hq : IsOrthogonalSeq μ q) (hc : IsCompact μ.support)
    (hi : μ.support.Infinite) {K : ℕ → ℝ → ℝ → ℝ} (hK : ∀ k, IsKernel (polyLE k) μ (K k))
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun k : ℕ ↦ (k + 1 : ℝ)⁻¹ * ∑ x ∈ (q (k + 1)).roots.toFinset, f x -
      (k + 1 : ℝ)⁻¹ * ∫ x, f x * K k x x ∂μ) atTop (𝓝 0) := by
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ μ.support ⊆ Icc (-R) R := by
    obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall 0
    refine ⟨max R 0, le_max_right _ _, fun x hx ↦ abs_le.1 ?_⟩
    have := hR hx
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  change Tendsto (discrepancy μ q K f) atTop (𝓝 0)
  -- the Lipschitz functions
  have hlip : ∀ (g : ℝ → ℝ) (L : ℝ≥0), LipschitzWith L g →
      Tendsto (discrepancy μ q K g) atTop (𝓝 0) := by
    intro g L hg
    refine squeeze_zero_norm
      (norm_discrepancy_le hq hc hi hK hR0 (fun x hx ↦ abs_le.2 (hR hx)) hg) ?_
    have h1 : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa using (h1.sqrt).const_mul ((L : ℝ) * R)
  -- approximation of a continuous function
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-R) R f hf.continuousOn (ε / 4)
    (by positivity)
  obtain ⟨L, hL⟩ : ∃ L, LipschitzOnWith L (fun x ↦ p.eval x) (Icc (-R) R) :=
    (Polynomial.contDiff_aeval (R := ℝ) (𝕜 := ℝ) p 1).contDiffOn.exists_lipschitzOnWith one_ne_zero
      (convex_Icc _ _) isCompact_Icc
  obtain ⟨g, hg, hgp⟩ := hL.extend_real
  have hfg : ∀ x ∈ Icc (-R) R, ‖f x - g x‖ ≤ ε / 4 := by
    intro x hx
    rw [← hgp hx, Real.norm_eq_abs, abs_sub_comm]
    exact (hp x hx).le
  filter_upwards [Metric.tendsto_nhds.1 (hlip g L hg) (ε / 4) (by positivity)] with k hk
  rw [dist_zero_right] at hk ⊢
  have := norm_le_norm_add_norm_sub' (discrepancy μ q K f k) (discrepancy μ q K g k)
  have := norm_discrepancy_sub_le hq hc hi hK hR hf hg.continuous hfg k
  linarith

end RealSampling
